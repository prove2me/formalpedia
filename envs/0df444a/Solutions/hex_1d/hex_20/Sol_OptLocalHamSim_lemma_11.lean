-- Prove2me | solution 1 for OptLocalHamSim.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:22:15.688816+00:00
-- url     : https://prove2.me/submissions/9de26161-bc78-4da4-a074-a6f70cf68fa6

import Mathlib
import Definitions.hex_d0.hex_3a.Def_ConstDepthUnitary_Gate
import Definitions.hex_4a.hex_07.Def_ConstDepthUnitary_Circuit
import Definitions.hex_58.hex_1e.Def_OptLocalHamSim_Site
import Definitions.hex_84.hex_3a.Def_OptLocalHamSim_IsNN
section
namespace OptLocalHamSim.Dev.L11

open ConstDepthUnitary

variable {k : ℕ}

/-- permutation matrix of qubits -/
def Pm (σ : Equiv.Perm (Fin k)) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  Matrix.of fun x y => if x = y ∘ σ.symm then 1 else 0

theorem Pm_one : Pm (1 : Equiv.Perm (Fin k)) = 1 := by
  refine Matrix.ext fun x y => ?_
  have h1 : ((1 : Equiv.Perm (Fin k)).symm : Fin k → Fin k) = id := rfl
  simp [Pm, Matrix.one_apply, h1]

theorem Pm_mul (σ τ : Equiv.Perm (Fin k)) : Pm (σ * τ) = Pm σ * Pm τ := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ τ.symm)]
  · simp only [Pm, Matrix.of_apply]
    have : y ∘ (σ * τ).symm = (y ∘ τ.symm) ∘ σ.symm := by
      ext i; simp [Equiv.Perm.mul_def]
    simp [this]
  · intro z _ hz
    simp only [Pm, Matrix.of_apply]
    by_cases h : z = y ∘ τ.symm
    · exact absurd h hz
    · simp [h]
  · simp

theorem Pm_swap_comm (i j i' j' : Fin k) (h : [i, j, i', j'].Nodup) :
    Pm (Equiv.swap i j) * Pm (Equiv.swap i' j') = Pm (Equiv.swap i' j') * Pm (Equiv.swap i j) := by
  rw [← Pm_mul, ← Pm_mul]
  exact congrArg Pm ((Equiv.Perm.disjoint_swap_swap h).commute).eq

theorem gate_matrix_swap (i j : Fin k) (h : i ≠ j) :
    (Gate.two i j h swap).matrix = Pm (Equiv.swap i j) := by
  refine Matrix.ext fun x y => ?_
  simp only [Gate.matrix, Pm, Matrix.of_apply, swap, swapMat]
  have key : ((∀ v, v ≠ i → v ≠ j → x v = y v) ∧ x i = y j ∧ x j = y i) ↔ x = y ∘ (Equiv.swap i j).symm := by
    rw [Equiv.symm_swap]
    constructor
    · rintro ⟨h1, h2, h3⟩
      funext v
      by_cases hv : v = i
      · subst hv; simp [h2]
      · by_cases hv2 : v = j
        · subst hv2; simp [h3]
        · simp [Equiv.swap_apply_of_ne_of_ne hv hv2, h1 v hv hv2]
    · intro H
      subst H
      refine ⟨fun v hv hv2 => by simp [Equiv.swap_apply_of_ne_of_ne hv hv2], by simp, by simp⟩
  by_cases H : x = y ∘ (Equiv.swap i j).symm
  · obtain ⟨h1, h2, h3⟩ := key.2 H
    rw [if_pos h1, if_pos (Prod.ext h2 h3), if_pos H]
  · rw [if_neg H]
    split_ifs with h1 h2
    · exact absurd (key.1 ⟨h1, (Prod.ext_iff.1 h2).1, (Prod.ext_iff.1 h2).2⟩) H
    · rfl
    · rfl

/-- entries are (time, index). -/
def far (a b : ℕ × ℕ) : Prop := a.2 + 2 ≤ b.2 ∨ b.2 + 2 ≤ a.2

/-- validity relation, for `a` before `b` in the sequential order. -/
def Rel (a b : ℕ × ℕ) : Prop := (a.1 = b.1 → far a b) ∧ (¬ far a b → a.1 < b.1)

def adj (k i : ℕ) : Equiv.Perm (Fin k) :=
  if h : i + 1 < k then Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩ else 1

def wordPerm (k : ℕ) : List (ℕ × ℕ) → Equiv.Perm (Fin k)
  | [] => 1
  | g :: L => wordPerm k L * adj k g.2

theorem wordPerm_append (L M : List (ℕ × ℕ)) :
    wordPerm k (L ++ M) = wordPerm k M * wordPerm k L := by
  induction L with
  | nil => simp [wordPerm]
  | cons a L ih => simp [wordPerm, ih, mul_assoc]

theorem adj_comm (i i' : ℕ) (h : i + 2 ≤ i' ∨ i' + 2 ≤ i) :
    Pm (adj k i) * Pm (adj k i') = Pm (adj k i') * Pm (adj k i) := by
  by_cases h1 : i + 1 < k
  · by_cases h2 : i' + 1 < k
    · simp only [adj, h1, h2, dite_true]
      apply Pm_swap_comm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Fin.ext_iff,
        List.nodup_nil, and_true]
      simp only [not_false_eq_true, and_true]
      omega
    · simp [adj, h2, Pm_one]
  · simp [adj, h1, Pm_one]

def layerMat (k t : ℕ) (L : List (ℕ × ℕ)) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  ((L.filter (fun g => g.1 = t)).map (fun g => Pm (adj k g.2))).prod

def lm (k : ℕ) (L : List (ℕ × ℕ)) : ℕ → Matrix (Fin k → Bool) (Fin k → Bool) ℂ
  | 0 => 1
  | T + 1 => layerMat k T L * lm k L T

theorem commute_layer (t : ℕ) (L : List (ℕ × ℕ)) (g : ℕ × ℕ)
    (hfar : ∀ a ∈ L, a.1 = t → far a g) :
    Pm (adj k g.2) * layerMat k t L = layerMat k t L * Pm (adj k g.2) := by
  unfold layerMat
  refine (Commute.list_prod_right _ _ ?_).eq
  intro M hM
  simp only [List.mem_map, List.mem_filter] at hM
  obtain ⟨a, ⟨ha, hat⟩, rfl⟩ := hM
  have := hfar a ha (by simpa using hat)
  unfold far at this
  exact (adj_comm _ _ (by omega))

theorem lm_snoc (L : List (ℕ × ℕ)) (g : ℕ × ℕ)
    (hfar : ∀ a ∈ L, g.1 ≤ a.1 → far a g) (T : ℕ) :
    lm k (L ++ [g]) T = if g.1 < T then Pm (adj k g.2) * lm k L T else lm k L T := by
  induction T with
  | zero => simp [lm]
  | succ T ih =>
    simp only [lm]
    have hl : layerMat k T (L ++ [g]) = if g.1 = T then layerMat k T L * Pm (adj k g.2) else layerMat k T L := by
      unfold layerMat
      by_cases h : g.1 = T <;> simp [List.filter_append, h]
    by_cases hlt : g.1 < T
    · have hne : g.1 ≠ T := by omega
      have hl' : layerMat k T (L ++ [g]) = layerMat k T L := by rw [hl, if_neg hne]
      rw [hl', ih, if_pos hlt, if_pos (by omega)]
      have hc := commute_layer (k := k) T L g (fun a ha hat => hfar a ha (by omega))
      rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc]
    · by_cases heq : g.1 = T
      · rw [hl, if_pos heq, ih, if_neg hlt, if_pos (by omega)]
        have hc := commute_layer (k := k) T L g (fun a ha hat => hfar a ha (by omega))
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (layerMat k T L), ← hc, Matrix.mul_assoc]
      · have hl' : layerMat k T (L ++ [g]) = layerMat k T L := by rw [hl, if_neg heq]
        rw [hl', ih, if_neg hlt, if_neg (by omega)]

theorem lm_eq (L : List (ℕ × ℕ)) (hv : L.Pairwise Rel) (T : ℕ) (hT : ∀ a ∈ L, a.1 < T) :
    lm k L T = Pm (wordPerm k L) := by
  induction L using List.reverseRecOn generalizing T with
  | nil =>
    induction T with
    | zero => simp [lm, wordPerm, Pm_one]
    | succ T ih => simp [lm, layerMat, ih, wordPerm, Pm_one]
  | append_singleton L g ih =>
    rw [List.pairwise_append] at hv
    obtain ⟨hvL, -, hvg⟩ := hv
    have hfar : ∀ a ∈ L, g.1 ≤ a.1 → far a g := by
      intro a ha hga
      have := hvg a ha g (by simp)
      by_contra hnf
      have := this.2 hnf
      omega
    rw [lm_snoc L g hfar, if_pos (hT g (by simp)), ih hvL T (fun a ha => hT a (by simp [ha])),
      wordPerm_append, Pm_mul]
    simp [wordPerm]

def chn (m r : ℕ) : List (ℕ × ℕ) := (List.range r).map fun d => (2 * m + d, m - 1 - d)

theorem adj_apply_succ (n i : ℕ) (x : Fin n) (hx : x.val = i + 1) (h : i + 1 < n) :
    (adj n i x).val = i := by
  have : x = ⟨i + 1, h⟩ := Fin.ext hx
  subst this
  simp [adj, h]

theorem adj_apply_of_ne (n i : ℕ) (x : Fin n) (h1 : x.val ≠ i) (h2 : x.val ≠ i + 1) :
    adj n i x = x := by
  by_cases h : i + 1 < n
  · simp only [adj, h, dite_true]
    exact Equiv.swap_apply_of_ne_of_ne (fun e => h1 (by simp [e])) (fun e => h2 (by simp [e]))
  · simp [adj, h]

theorem chn_succ (m r : ℕ) : chn m (r + 1) = chn m r ++ [(2 * m + r, m - 1 - r)] := by
  simp [chn, List.range_succ]

theorem chn_apply (n m : ℕ) (hm : m < n) :
    ∀ r, r ≤ m → ((wordPerm n (chn m r)) ⟨m, hm⟩).val = m - r := by
  intro r
  induction r with
  | zero => intro _; simp [chn, wordPerm]
  | succ r ih =>
    intro hr
    rw [chn_succ, wordPerm_append]
    simp only [wordPerm, Equiv.Perm.mul_apply, one_mul]
    have h1 := ih (by omega)
    rw [adj_apply_succ n (m - 1 - r) _ (by omega) (by omega)]
    omega

theorem chn_fix (n m : ℕ) (hm : m < n) :
    ∀ r, r ≤ m → ∀ x : Fin n, m < x.val → wordPerm n (chn m r) x = x := by
  intro r
  induction r with
  | zero => intro _ x _; simp [chn, wordPerm]
  | succ r ih =>
    intro hr x hx
    rw [chn_succ, wordPerm_append]
    simp only [wordPerm, Equiv.Perm.mul_apply, one_mul]
    rw [ih (by omega) x hx]
    exact adj_apply_of_ne _ _ x (by omega) (by omega)

theorem chn_valid (m r : ℕ) (hr : r ≤ m) : (chn m r).Pairwise Rel := by
  unfold chn
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range (n := r)).imp_of_mem ?_
  intro a b ha hb hab
  rw [List.mem_range] at ha hb
  unfold Rel far
  simp only
  constructor <;> intro h <;> omega

theorem decomp (n : ℕ) : ∀ m, m ≤ n → ∀ σ : Equiv.Perm (Fin n), (∀ x : Fin n, m ≤ x.val → σ x = x) →
    ∃ L : List (ℕ × ℕ), L.Pairwise Rel ∧ (∀ g ∈ L, g.2 + 1 < m ∧ g.1 + g.2 + 4 ≤ 3 * m) ∧
      L.length ≤ m * m ∧ wordPerm n L = σ := by
  intro m
  induction m with
  | zero =>
    intro _ σ hσ
    refine ⟨[], List.Pairwise.nil, by simp, by simp, ?_⟩
    ext x
    simp [wordPerm, hσ x (by omega)]
  | succ m ih =>
    intro hmn σ hσ
    have hm : m < n := by omega
    set x0 : Fin n := ⟨m, hm⟩ with hx0
    set p := σ x0 with hp
    have hpm : p.val ≤ m := by
      by_contra hcon
      rw [not_le] at hcon
      have h1 : σ p = p := hσ p (by omega)
      have h2 : p = x0 := σ.injective (by rw [h1])
      rw [h2] at hcon
      simp [hx0] at hcon
    set r := m - p.val with hr
    set c := wordPerm n (chn m r) with hc
    have hcx0 : c x0 = p := by
      apply Fin.ext
      rw [hc, chn_apply n m hm r (by omega)]
      omega
    have hcfix : ∀ x : Fin n, m < x.val → c x = x := chn_fix n m hm r (by omega)
    set τ := c⁻¹ * σ with hτ
    have hτfix : ∀ x : Fin n, m ≤ x.val → τ x = x := by
      intro x hx
      rw [hτ, Equiv.Perm.mul_apply]
      by_cases hxm : x.val = m
      · have : x = x0 := Fin.ext hxm
        rw [this, ← hp, ← hcx0]; simp
      · have h1 : σ x = x := hσ x (by omega)
        rw [h1]
        have := hcfix x (by omega)
        rw [Equiv.Perm.inv_eq_iff_eq]; exact this.symm
    obtain ⟨L', hv', hb', hl', hw'⟩ := ih (by omega) τ hτfix
    refine ⟨L' ++ chn m r, ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hv', chn_valid m r (by omega), ?_⟩
      intro a ha b hb
      have h1 := hb' a ha
      unfold chn at hb
      rw [List.mem_map] at hb
      obtain ⟨d, hd, rfl⟩ := hb
      rw [List.mem_range] at hd
      unfold Rel far
      simp only
      constructor <;> intro h <;> omega
    · intro g hg
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · have := hb' g hg; omega
      · unfold chn at hg
        rw [List.mem_map] at hg
        obtain ⟨d, hd, rfl⟩ := hg
        rw [List.mem_range] at hd
        simp only
        omega
    · rw [List.length_append]
      have : (chn m r).length = r := by simp [chn]
      rw [this]
      have hr' : r ≤ m := by omega
      nlinarith [hl', hr']
    · rw [wordPerm_append, hw', ← hc, hτ]
      simp

def gateOf (k i : ℕ) : Option (Gate (Fin k)) :=
  if h : i + 1 < k then
    some (Gate.two ⟨i, by omega⟩ ⟨i + 1, h⟩ (by simp [Fin.ext_iff]) OptLocalHamSim.swap)
  else none

theorem gateOf_eq (k i : ℕ) (h : i + 1 < k) :
    gateOf k i = some (Gate.two ⟨i, by omega⟩ ⟨i + 1, h⟩ (by simp [Fin.ext_iff]) OptLocalHamSim.swap) := by
  simp [gateOf, h]

theorem gateOf_matrix (k i : ℕ) (g : Gate (Fin k)) (hg : gateOf k i = some g) :
    g.matrix = Pm (adj k i) := by
  by_cases h : i + 1 < k
  · rw [gateOf_eq k i h] at hg
    cases hg
    rw [gate_matrix_swap]
    simp [adj, h]
  · simp [gateOf, h] at hg

def layerOf (k : ℕ) (L : List (ℕ × ℕ)) (hv : L.Pairwise Rel) (t : ℕ) : Layer (Fin k) where
  gates := (L.filter (fun g => g.1 = t)).filterMap (fun g => gateOf k g.2)
  disjoint := by
    rw [List.pairwise_filterMap]
    refine ((hv.filter (fun g => decide (g.1 = t))).imp_of_mem ?_)
    intro a b ha hb hab g hg g' hg'
    rw [List.mem_filter] at ha hb
    have hat : a.1 = t := by simpa using ha.2
    have hbt : b.1 = t := by simpa using hb.2
    have hfar : far a b := hab.1 (by omega)
    unfold gateOf at hg hg'
    split_ifs at hg hg' with h1 h2
    cases hg
    cases hg'
    simp only [Gate.support, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    unfold far at hfar
    intro x hx hx'
    omega

theorem layerOf_matrix (k : ℕ) (L : List (ℕ × ℕ)) (hv : L.Pairwise Rel)
    (hidx : ∀ g ∈ L, g.2 + 1 < k) (t : ℕ) :
    (layerOf k L hv t).matrix = layerMat k t L := by
  unfold Layer.matrix layerOf layerMat
  simp only
  have : ∀ l : List (ℕ × ℕ), (∀ g ∈ l, g.2 + 1 < k) →
      ((l.filterMap (fun g => gateOf k g.2)).map Gate.matrix).prod =
        (l.map (fun g => Pm (adj k g.2))).prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := hl a (by simp)
      have hl' : ∀ g ∈ l, g.2 + 1 < k := fun g hg => hl g (by simp [hg])
      simp only [List.filterMap_cons, gateOf_eq k a.2 ha, List.map_cons, List.prod_cons]
      rw [ih hl', gateOf_matrix k a.2 _ (gateOf_eq k a.2 ha)]
  exact this _ (fun g hg => hidx g (List.mem_filter.1 hg).1)

theorem circ_matrix_append (cs : List (Layer (Fin k))) (c : Layer (Fin k)) :
    Circuit.matrix (cs ++ [c]) = c.matrix * Circuit.matrix cs := by
  induction cs with
  | nil => simp [Circuit.matrix]
  | cons l cs ih => simp [Circuit.matrix, ih, Matrix.mul_assoc]

theorem circ_matrix_range (L : List (ℕ × ℕ)) (hv : L.Pairwise Rel)
    (hidx : ∀ g ∈ L, g.2 + 1 < k) (T : ℕ) :
    Circuit.matrix ((List.range T).map (layerOf k L hv)) = lm k L T := by
  induction T with
  | zero => simp [Circuit.matrix, lm]
  | succ T ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, circ_matrix_append, ih,
      layerOf_matrix k L hv hidx]
    rfl

theorem list_sum_range (f : ℕ → ℕ) (T : ℕ) :
    ((List.range T).map f).sum = ∑ t ∈ Finset.range T, f t := by
  induction T with
  | zero => simp
  | succ T ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem sum_filter_len (L : List (ℕ × ℕ)) (T : ℕ) (h : ∀ a ∈ L, a.1 < T) :
    (∑ t ∈ Finset.range T, (L.filter (fun g => g.1 = t)).length) = L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 : ∀ x ∈ L, x.1 < T := fun x hx => h x (by simp [hx])
    have h2 : a.1 < T := h a (by simp)
    have : ∀ t, ((a :: L).filter (fun g => g.1 = t)).length =
        (if a.1 = t then 1 else 0) + (L.filter (fun g => g.1 = t)).length := by
      intro t
      by_cases ht : a.1 = t <;> simp [List.filter_cons, ht] <;> omega
    simp only [this, Finset.sum_add_distrib, ih h1]
    rw [Finset.sum_ite_eq]
    simp [h2]
    omega

end OptLocalHamSim.Dev.L11

namespace OptLocalHamSim

theorem chk_lemma_11 :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)),
      ∃ U : ConstDepthUnitary.Circuit (Fin k),
        (∀ l ∈ U, ∀ g ∈ l.gates, ∃ (i j : Fin k) (hij : i ≠ j),
          g = ConstDepthUnitary.Gate.two i j hij swap ∧ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)) ∧
        (U.depth : ℝ) ≤ C * k ∧ (U.size : ℝ) ≤ C * (k : ℝ) ^ 2 ∧
        ConstDepthUnitary.Circuit.matrix U = Matrix.of fun x y => if x = y ∘ σ.symm then 1 else 0 := by
  refine ⟨3, by norm_num, fun k σ => ?_⟩
  obtain ⟨L, hv, hb, hl, hw⟩ := Dev.L11.decomp k k le_rfl σ (fun x hx => absurd x.2 (by omega))
  have hidx : ∀ g ∈ L, g.2 + 1 < k := fun g hg => (hb g hg).1
  have htime : ∀ g ∈ L, g.1 < 3 * k := fun g hg => by have := hb g hg; omega
  refine ⟨(List.range (3 * k)).map (Dev.L11.layerOf k L hv), ?_, ?_, ?_, ?_⟩
  · intro l hl g hg
    rw [List.mem_map] at hl
    obtain ⟨t, -, rfl⟩ := hl
    simp only [Dev.L11.layerOf] at hg
    rw [List.mem_filterMap] at hg
    obtain ⟨a, ha, hga⟩ := hg
    have ha' := hidx a (List.mem_filter.1 ha).1
    rw [Dev.L11.gateOf_eq k a.2 ha'] at hga
    cases hga
    exact ⟨⟨a.2, by omega⟩, ⟨a.2 + 1, ha'⟩, by simp [Fin.ext_iff], rfl, Or.inl rfl⟩
  · simp [ConstDepthUnitary.Circuit.depth]
  · have e : (ConstDepthUnitary.Circuit.size ((List.range (3 * k)).map (Dev.L11.layerOf k L hv))) =
        ∑ t ∈ Finset.range (3 * k), ((L.filter (fun g => g.1 = t)).filterMap (fun g => Dev.L11.gateOf k g.2)).length := by
      rw [← Dev.L11.list_sum_range]
      simp [ConstDepthUnitary.Circuit.size, Function.comp_def, Dev.L11.layerOf]
    have h1 : (ConstDepthUnitary.Circuit.size ((List.range (3 * k)).map (Dev.L11.layerOf k L hv))) ≤ L.length := by
      rw [e, ← Dev.L11.sum_filter_len L (3 * k) htime]
      exact Finset.sum_le_sum fun t _ => List.length_filterMap_le _ _
    have h2 : (L.length : ℝ) ≤ (k : ℝ) * k := by exact_mod_cast hl
    have h3 : ((ConstDepthUnitary.Circuit.size ((List.range (3 * k)).map (Dev.L11.layerOf k L hv)) : ℕ) : ℝ) ≤ L.length := by
      exact_mod_cast h1
    nlinarith [sq_nonneg (k : ℝ)]
  · rw [Dev.L11.circ_matrix_range L hv hidx, Dev.L11.lm_eq L hv _ htime, hw]
    rfl

end OptLocalHamSim
end

theorem solution : type_of% @OptLocalHamSim.chk_lemma_11 := @OptLocalHamSim.chk_lemma_11
