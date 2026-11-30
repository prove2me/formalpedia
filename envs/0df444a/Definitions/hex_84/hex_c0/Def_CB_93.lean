-- Prove2me | Definitions.hex_84.hex_c0.Def_CB_93
-- name    : CB_93
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:01:57.961543+00:00
-- url     : https://prove2.me/theorems/84c0c571-cabb-5617-9895-731eede8f964
-- title:
--   Coordinating Boundaries library, part 93
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.DAG.Walk`, `Solutions.DAG.Flow` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_60`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_ab.hex_19.Def_CB_60

section
open Classical
namespace CoordBoundaries.Throughput.M2.DAG
open Alg Smp M1
def strip (a : WArc) : Arc := (a.1, a.2.1, a.2.2.1)
def Chain : ℕ → List Arc → ℕ → Prop
  | x, [], y => x = y
  | x, a :: as, y => a.1 = x ∧ Chain a.2.1 as y
def labs (as : List Arc) : List ℕ := as.flatMap fun a => a.2.2.toList
theorem flatMap_congr' {α β : Type*} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]
theorem sum_flatMap' {α β : Type*} (l : List α) (F : α → List β) (g : β → ℝ) :
    ((l.flatMap F).map g).sum = (l.map fun a => ((F a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
theorem wOf_nonneg (a : WArc) : 0 ≤ wOf a := by
  unfold wOf qOf; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
theorem sum_nonneg' {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum := List.sum_nonneg (by simpa using h)
theorem outW_nonneg (G : WDag) (v : ℕ) : 0 ≤ outW G v :=
  sum_nonneg' _ _ (fun a _ => wOf_nonneg a)
theorem inW_nonneg (G : WDag) (v : ℕ) : 0 ≤ inW G v :=
  sum_nonneg' _ _ (fun a _ => wOf_nonneg a)
theorem wOf_zero_of_outW {G : WDag} {v : ℕ} (h : outW G v = 0) {a : WArc} (ha : a ∈ G)
    (hv : a.1 = v) : wOf a = 0 := by
  unfold outW at h
  have hn : ∀ x ∈ (G.filter fun a => a.1 == v).map wOf, 0 ≤ x := by
    simp only [List.mem_map]; rintro x ⟨b, -, rfl⟩; exact wOf_nonneg b
  by_contra hne
  have hpos : 0 < wOf a := lt_of_le_of_ne (wOf_nonneg a) (Ne.symm hne)
  have := List.single_le_sum hn _ (List.mem_map.2 ⟨a, by simp [ha, hv], rfl⟩)
  linarith
theorem wOf_le_inW {G : WDag} {a : WArc} (ha : a ∈ G) : wOf a ≤ inW G a.2.1 := by
  unfold inW
  refine List.single_le_sum (by simp only [List.mem_map]; rintro x ⟨b, -, rfl⟩; exact wOf_nonneg b)
    _ (List.mem_map.2 ⟨a, by simp [ha], rfl⟩)
theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)
theorem le_topNode {G : WDag} {a : WArc} (ha : a ∈ G) : a.2.1 ≤ topNode G :=
  le_foldr_max (List.mem_map.2 ⟨a, ha, rfl⟩)
section
variable (G : WDag)
def cnt (v : ℕ) : ℕ := G.countP fun a => decide (v ≤ a.1)
theorem cnt_le (v : ℕ) : cnt G v ≤ G.length := List.countP_le_length
theorem countP_lt_of {α : Type*} {l : List α} {p q : α → Bool} (hpq : ∀ x ∈ l, p x → q x)
    {b : α} (hb : b ∈ l) (hq : q b) (hp : ¬ p b) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at hb
  | cons x l ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.1 hb with h | h
    · subst h
      have := List.countP_mono_left (l := l) (fun y hy => hpq y (by simp [hy]))
      simp only [hq, if_true]; rw [if_neg hp]; omega
    · have h1 := ih (fun y hy => hpq y (by simp [hy])) h
      by_cases hx : p x
      · simp [hx, hpq x (by simp) hx]; omega
      · rw [if_neg hx]; split <;> omega
variable {G}
theorem cnt_head_lt (hlt : ∀ a ∈ G, a.1 < a.2.1) {a : WArc} (ha : a ∈ G) :
    cnt G a.2.1 < cnt G a.1 := by
  unfold cnt
  refine countP_lt_of (fun x _ h => ?_) ha (by simp) ?_
  · simp only [decide_eq_true_eq] at h ⊢; exact le_trans (le_of_lt (hlt a ha)) h
  · simp only [decide_eq_true_eq, not_le]; exact hlt a ha
theorem outW_zero_of_cnt {v : ℕ} (h : cnt G v = 0) : outW G v = 0 := by
  unfold outW
  have : G.filter (fun a => a.1 == v) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha hav
    unfold cnt at h
    rw [List.countP_eq_zero] at h
    have := h a ha
    simp only [beq_iff_eq] at hav
    simp [hav] at this
  simp [this]
theorem walks_succ (hlt : ∀ a ∈ G, a.1 < a.2.1) :
    ∀ f v, cnt G v ≤ f → walks G (f + 1) v = walks G f v := by
  intro f
  induction f with
  | zero =>
    intro v hv
    have h0 : outW G v = 0 := outW_zero_of_cnt (by omega)
    simp [walks, h0]
  | succ f ih =>
    intro v hv
    rw [walks, walks]
    split_ifs with h0
    · rfl
    · refine flatMap_congr' (fun a ha => ?_)
      simp only [List.mem_filter, beq_iff_eq] at ha
      have := cnt_head_lt hlt ha.1
      rw [ha.2] at this
      rw [ih a.2.1 (by omega)]
theorem walks_stable (hlt : ∀ a ∈ G, a.1 < a.2.1) (v : ℕ) :
    ∀ d f, cnt G v ≤ f → walks G (f + d) v = walks G f v := by
  intro d
  induction d with
  | zero => intro f _; rfl
  | succ d ih =>
    intro f hf
    rw [← Nat.add_assoc, walks_succ hlt _ v (by omega), ih f hf]
theorem walksL_succ (hlt : ∀ a ∈ G, a.1 < a.2.1) (v : ℕ) :
    walks G (G.length + 1) v = walks G G.length v :=
  walks_succ hlt _ v (cnt_le G v)
theorem walksL_zero (hlt : ∀ a ∈ G, a.1 < a.2.1) {v : ℕ} (h : outW G v = 0) :
    walks G G.length v = [([], 1)] := by
  rw [← walksL_succ hlt]; simp [walks, h]
theorem walksL_rec (hlt : ∀ a ∈ G, a.1 < a.2.1) {v : ℕ} (h : outW G v ≠ 0) :
    walks G G.length v = (G.filter fun a => a.1 == v).flatMap fun a =>
      (walks G G.length a.2.1).map fun w => (a.2.2.1.toList ++ w.1, wOf a / outW G v * w.2) := by
  rw [← walksL_succ hlt]; simp [walks, h]
theorem sum_div_outW {v : ℕ} (h : outW G v ≠ 0) :
    ((G.filter fun a => a.1 == v).map fun a => wOf a / outW G v).sum = 1 := by
  have : ((G.filter fun a => a.1 == v).map fun a => wOf a / outW G v) =
      ((G.filter fun a => a.1 == v).map fun a => wOf a * (outW G v)⁻¹) := by
    simp [div_eq_mul_inv]
  rw [this, List.sum_map_mul_right]
  change outW G v * (outW G v)⁻¹ = 1
  exact mul_inv_cancel₀ h
theorem mass_one (hlt : ∀ a ∈ G, a.1 < a.2.1) :
    ∀ v, ((walks G G.length v).map (·.2)).sum = 1 := by
  suffices ∀ n v, cnt G v = n → ((walks G G.length v).map (·.2)).sum = 1 from
    fun v => this _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv
    by_cases h0 : outW G v = 0
    · rw [walksL_zero hlt h0]; simp
    · rw [walksL_rec hlt h0, sum_flatMap']
      rw [← sum_div_outW h0]
      congr 1
      refine List.map_congr_left (fun a ha => ?_)
      simp only [List.mem_filter, beq_iff_eq] at ha
      have hc := cnt_head_lt hlt ha.1
      rw [ha.2, hv] at hc
      rw [List.map_map]
      have : ((walks G G.length a.2.1).map ((·.2) ∘ fun w : List ℕ × ℝ =>
          (a.2.2.1.toList ++ w.1, wOf a / outW G v * w.2))) =
          (walks G G.length a.2.1).map fun w => wOf a / outW G v * w.2 := by
        simp [Function.comp_def]
      rw [this, List.sum_map_mul_left]
      have := ih _ hc a.2.1 rfl
      rw [this, mul_one]
noncomputable def Sx (φ : ℕ → ℝ) (v : ℕ) : ℝ :=
  ((walks G G.length v).map fun w => w.2 * (w.1.map φ).sum).sum
noncomputable def psi (φ : ℕ → ℝ) (a : WArc) : ℝ := (a.2.2.1.toList.map φ).sum
theorem Sx_zero (hlt : ∀ a ∈ G, a.1 < a.2.1) (φ : ℕ → ℝ) {v : ℕ} (h : outW G v = 0) :
    Sx (G := G) φ v = 0 := by
  unfold Sx; rw [walksL_zero hlt h]; simp
theorem Sx_rec (hlt : ∀ a ∈ G, a.1 < a.2.1) (φ : ℕ → ℝ) {v : ℕ} (h : outW G v ≠ 0) :
    Sx (G := G) φ v = ((G.filter fun a => a.1 == v).map fun a =>
      wOf a / outW G v * (psi φ a + Sx (G := G) φ a.2.1)).sum := by
  unfold Sx
  rw [walksL_rec hlt h, sum_flatMap']
  congr 1
  refine List.map_congr_left (fun a _ => ?_)
  rw [List.map_map]
  have hm := mass_one hlt a.2.1
  have : ((walks G G.length a.2.1).map ((fun w : List ℕ × ℝ => w.2 * (w.1.map φ).sum) ∘
      fun w : List ℕ × ℝ => (a.2.2.1.toList ++ w.1, wOf a / outW G v * w.2))) =
      (walks G G.length a.2.1).map fun w => wOf a / outW G v * (psi φ a * w.2 + w.2 * (w.1.map φ).sum) := by
    refine List.map_congr_left (fun w _ => ?_)
    simp only [Function.comp_apply, List.map_append, List.sum_append, psi]
    ring
  rw [this, List.sum_map_mul_left, List.sum_map_add, List.sum_map_mul_left, hm, mul_one]
theorem sum_by_key {α : Type*} (l : List α) (κ : α → ℕ) (F : α → ℝ) (V : Finset ℕ)
    (hV : ∀ a ∈ l, κ a ∈ V) :
    (l.map F).sum = ∑ v ∈ V, ((l.filter fun a => κ a == v).map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : ∀ v, (((a :: l).filter fun b => κ b == v).map F).sum =
        (if κ a = v then F a else 0) + ((l.filter fun b => κ b == v).map F).sum := by
      intro v; by_cases h : κ a = v <;> simp [List.filter_cons, h]
    rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [hV a (by simp), if_true, List.map_cons, List.sum_cons]
    rw [ih (fun b hb => hV b (by simp [hb]))]
theorem inW_zero_root (hlt : ∀ a ∈ G, a.1 < a.2.1) : inW G 0 = 0 := by
  unfold inW
  have : G.filter (fun a => a.2.1 == 0) = [] := by
    rw [List.filter_eq_nil_iff]; intro a ha h
    simp only [beq_iff_eq] at h; have := hlt a ha; omega
  simp [this]
theorem outW_top (hlt : ∀ a ∈ G, a.1 < a.2.1) : outW G (topNode G) = 0 := by
  unfold outW
  have : G.filter (fun a => a.1 == topNode G) = [] := by
    rw [List.filter_eq_nil_iff]; intro a ha h
    simp only [beq_iff_eq] at h; have := hlt a ha; have := le_topNode ha; omega
  simp [this]
theorem Sx_root (hF : FlowOK G) (φ : ℕ → ℝ) :
    outW G 0 * Sx (G := G) φ 0 = (G.map fun a => wOf a * psi φ a).sum := by
  have hlt := hF.1
  set V : Finset ℕ := (G.map (·.1) ++ G.map (·.2.1)).toFinset ∪ {0}
  have hVt : ∀ a ∈ G, a.1 ∈ V := fun a ha => by
    simp only [V, Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_map]
    left; left; exact ⟨a, ha, rfl⟩
  have hVh : ∀ a ∈ G, a.2.1 ∈ V := fun a ha => by
    simp only [V, Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_map]
    left; right; exact ⟨a, ha, rfl⟩
  have h1 : (G.map fun a => wOf a * Sx (G := G) φ a.1).sum =
      (G.map fun a => wOf a * (psi φ a + Sx (G := G) φ a.2.1)).sum := by
    rw [sum_by_key G (·.1) _ V hVt, sum_by_key G (·.1) _ V hVt]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases h0 : outW G v = 0
    · have hz : ∀ a ∈ G.filter (fun a => a.1 == v), wOf a = 0 := fun a ha => by
        simp only [List.mem_filter, beq_iff_eq] at ha; exact wOf_zero_of_outW h0 ha.1 ha.2
      have e : ∀ F : WArc → ℝ, ((G.filter fun a => a.1 == v).map fun a => wOf a * F a).sum = 0 :=
        fun F => List.sum_eq_zero (by
          simp only [List.mem_map]; rintro x ⟨a, ha, rfl⟩; rw [hz a ha, zero_mul])
      rw [e, e]
    · have e1 : ((G.filter fun a => a.1 == v).map fun a => wOf a * Sx (G := G) φ a.1).sum =
          outW G v * Sx (G := G) φ v := by
        rw [List.map_congr_left (g := fun a => wOf a * Sx (G := G) φ v) (fun a ha => by
          simp only [List.mem_filter, beq_iff_eq] at ha; rw [ha.2]), List.sum_map_mul_right]
        rfl
      rw [e1, Sx_rec hlt φ h0, ← List.sum_map_mul_left]
      congr 1; refine List.map_congr_left (fun a _ => ?_)
      field_simp
  have h2 : (G.map fun a => wOf a * Sx (G := G) φ a.1).sum = ∑ v ∈ V, outW G v * Sx (G := G) φ v := by
    rw [sum_by_key G (·.1) _ V hVt]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [List.map_congr_left (g := fun a => wOf a * Sx (G := G) φ v) (fun a ha => by
      simp only [List.mem_filter, beq_iff_eq] at ha; rw [ha.2]), List.sum_map_mul_right]; rfl
  have h3 : (G.map fun a => wOf a * Sx (G := G) φ a.2.1).sum = ∑ v ∈ V, inW G v * Sx (G := G) φ v := by
    rw [sum_by_key G (·.2.1) _ V hVh]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [List.map_congr_left (g := fun a => wOf a * Sx (G := G) φ v) (fun a ha => by
      simp only [List.mem_filter, beq_iff_eq] at ha; rw [ha.2]), List.sum_map_mul_right]; rfl
  have h4 : ∑ v ∈ V, (outW G v - inW G v) * Sx (G := G) φ v = outW G 0 * Sx (G := G) φ 0 := by
    rw [Finset.sum_eq_single_of_mem 0 (by simp [V])]
    · rw [inW_zero_root hlt, sub_zero]
    · intro v _ hv0
      by_cases ht : v = topNode G
      · rw [ht, Sx_zero hlt φ (outW_top hlt), mul_zero]
      · rw [hF.2 v hv0 ht, sub_self, zero_mul]
  have h5 : (G.map fun a => wOf a * (psi φ a + Sx (G := G) φ a.2.1)).sum =
      (G.map fun a => wOf a * psi φ a).sum + (G.map fun a => wOf a * Sx (G := G) φ a.2.1).sum := by
    rw [← List.sum_map_add]; congr 1; refine List.map_congr_left (fun a _ => by ring)
  rw [← h4]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [← h2, ← h3, h1, h5]; ring
theorem walk_chain (hlt : ∀ a ∈ G, a.1 < a.2.1) :
    ∀ v, ∀ w ∈ walks G G.length v, w.2 ≠ 0 → ∃ e as, Chain v as e ∧ (∀ a ∈ as, a ∈ G.map strip) ∧
      w.1 = labs as ∧ outW G e = 0 ∧ (e = v ∨ 0 < inW G e) := by
  suffices ∀ n v, cnt G v = n → ∀ w ∈ walks G G.length v, w.2 ≠ 0 → ∃ e as, Chain v as e ∧
      (∀ a ∈ as, a ∈ G.map strip) ∧ w.1 = labs as ∧ outW G e = 0 ∧ (e = v ∨ 0 < inW G e) from
    fun v => this _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv w hw hw0
    by_cases h0 : outW G v = 0
    · rw [walksL_zero hlt h0] at hw
      simp only [List.mem_singleton] at hw
      subst hw
      refine ⟨v, [], ?_, by simp, ?_, h0, Or.inl rfl⟩ <;> rfl
    · rw [walksL_rec hlt h0] at hw
      simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_map] at hw
      obtain ⟨a, ⟨haG, hav⟩, w', hw', rfl⟩ := hw
      simp only at hw0
      have hw'0 : w'.2 ≠ 0 := fun h => hw0 (by rw [h, mul_zero])
      have ha0 : wOf a ≠ 0 := fun h => hw0 (by rw [h, zero_div, zero_mul])
      have hc := cnt_head_lt hlt haG
      rw [hav, hv] at hc
      obtain ⟨e, as, hch, hmem, hl, he0, he⟩ := ih _ hc a.2.1 rfl w' hw' hw'0
      refine ⟨e, strip a :: as, ⟨hav, hch⟩, ?_, ?_, he0, Or.inr ?_⟩
      · intro b hb
        rcases List.mem_cons.1 hb with h | h
        · exact h ▸ List.mem_map.2 ⟨a, haG, rfl⟩
        · exact hmem b h
      · simp [labs, hl, strip]
      · rcases he with h | h
        · rw [h]; exact lt_of_lt_of_le (lt_of_le_of_ne (wOf_nonneg a) (Ne.symm ha0)) (wOf_le_inW haG)
        · exact h
theorem walk_root_chain (hF : FlowOK G) (h0 : 0 < outW G 0) :
    ∀ w ∈ walks G G.length 0, w.2 ≠ 0 → ∃ as, Chain 0 as (topNode G) ∧
      (∀ a ∈ as, a ∈ G.map strip) ∧ w.1 = labs as := by
  intro w hw hw0
  obtain ⟨e, as, hch, hmem, hl, he0, he⟩ := walk_chain hF.1 0 w hw hw0
  refine ⟨as, ?_, hmem, hl⟩
  rcases he with h | h
  · subst h; exact absurd he0 (ne_of_gt h0)
  · by_cases ht : e = topNode G
    · exact ht ▸ hch
    · have he00 : e ≠ 0 := by rintro rfl; rw [inW_zero_root hF.1] at h; exact lt_irrefl _ h
      rw [hF.2 e he00 ht, he0] at h; exact absurd h (lt_irrefl _)
end
theorem mem_jobsF' (n : ℕ) (l : List ℕ) (j : Fin n) : j ∈ jobsF n l ↔ (j : ℕ) ∈ l := by
  unfold jobsF
  simp only [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    split_ifs at h with hlt
    · cases h; exact ha
  · intro h; exact ⟨j, h, by simp⟩
theorem sum_fib {α β : Type*} [DecidableEq β] (W : List α) (key : α → β) (g : α → ℝ)
    (S : Finset β) :
    ∑ C ∈ S, ((W.filter fun w => decide (key w = C)).map g).sum =
      (W.map fun w => if key w ∈ S then g w else 0).sum := by
  induction W with
  | nil => simp
  | cons a W ih =>
    have h1 : ∀ C, (((a :: W).filter fun w => decide (key w = C)).map g).sum =
        (if key a = C then g a else 0) + ((W.filter fun w => decide (key w = C)).map g).sum := by
      intro C; by_cases h : key a = C <;> simp [List.filter_cons, h]
    rw [Finset.sum_congr rfl (fun C _ => h1 C), Finset.sum_add_distrib, Finset.sum_ite_eq, ih]
    simp
theorem count_nodup_real {l : List ℕ} (hnd : l.Nodup) (j : ℕ) :
    (l.map fun x => if x = j then (1 : ℝ) else 0).sum = if j ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, ih hnd.2, List.mem_cons]
    by_cases h : a = j
    · subst h; simp [hnd.1]
    · simp [h, Ne.symm h]
theorem labW_eq (G : WDag) {n : ℕ} (j : Fin n) :
    (G.map fun a => wOf a * psi (fun x => if x = (j : ℕ) then (1 : ℝ) else 0) a).sum = labW G j := by
  unfold labW psi
  induction G with
  | nil => simp
  | cons a G ih =>
    rcases a with ⟨x, y, o, w⟩
    rcases o with _ | o
    · simpa using ih
    · by_cases h : o = (j : ℕ)
      · subst h; simp [List.filter_cons, ih]
      · simp [List.filter_cons, h, ih]
theorem walk_marg {G : WDag} (hF : FlowOK G) (h0 : 0 < outW G 0) {n : ℕ}
    (hpath : ∀ as, Chain 0 as (topNode G) → (∀ a ∈ as, a ∈ G.map strip) →
      (labs as).Nodup ∧ ∀ x ∈ labs as, x < n) (j : Fin n) :
    ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => j ∈ C), walkLaw n G C =
      labW G j / outW G 0 := by
  have hlt := hF.1
  unfold walkLaw
  rw [sum_fib (walks G G.length 0) (fun w => jobsF n w.1) (·.2)]
  set φ : ℕ → ℝ := fun x => if x = (j : ℕ) then 1 else 0
  have hterm : ∀ w ∈ walks G G.length 0,
      (if jobsF n w.1 ∈ Finset.univ.filter (fun C : Finset (Fin n) => j ∈ C) then w.2 else 0) =
        w.2 * (w.1.map φ).sum := by
    intro w hw
    by_cases hw0 : w.2 = 0
    · simp [hw0]
    · obtain ⟨as, hch, hmem, hl⟩ := walk_root_chain hF h0 w hw hw0
      obtain ⟨hnd, -⟩ := hpath as hch hmem
      rw [← hl] at hnd
      rw [count_nodup_real hnd]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_jobsF']
      split_ifs <;> simp
  rw [List.map_congr_left hterm]
  change Sx (G := G) φ 0 = _
  have hroot := Sx_root hF φ
  rw [labW_eq G j] at hroot
  rw [eq_div_iff (ne_of_gt h0), ← hroot, mul_comm]
end CoordBoundaries.Throughput.M2.DAG
end
section
open Classical
namespace CoordBoundaries.Throughput.M2.DAG
open Alg M1
theorem withW_map (G : List Arc) (f : Arc → ℕ) :
    withW G ((G.map f).map fun x => (x, 1)) = G.map fun a => (a.1, a.2.1, a.2.2, (f a, 1)) := by
  induction G with
  | nil => rfl
  | cons a G ih => simp only [List.map_cons, withW, List.zipWith_cons_cons] at ih ⊢; rw [ih]
theorem strip_withW : ∀ (G : List Arc) (ws : List (ℕ × ℕ)), ws.length = G.length →
    (withW G ws).map strip = G
  | [], [], _ => rfl
  | a :: G, w :: ws, h => by
    simp only [withW, List.zipWith_cons_cons, List.map_cons, strip] at h ⊢
    have := strip_withW G ws (by simpa using h)
    simp only [withW] at this
    rw [this]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
theorem chain_count : ∀ (pa : List Arc) (x y : ℕ), Chain x pa y → ∀ v,
    (pa.filter fun a => a.1 == v).length + (if v = y then 1 else 0) =
      (pa.filter fun a => a.2.1 == v).length + (if v = x then 1 else 0) := by
  intro pa
  induction pa with
  | nil => intro x y h v; simp only [Chain] at h; subst h; simp
  | cons a pa ih =>
    intro x y h v
    obtain ⟨hx, h'⟩ := h
    have := ih _ _ h' v
    simp only [List.filter_cons, beq_iff_eq]
    by_cases h1 : a.1 = v <;> by_cases h2 : a.2.1 = v <;> by_cases h3 : v = x <;>
      simp only [h1, h2, if_true, if_false, List.length_cons] <;> split_ifs at this ⊢ <;> omega
theorem chain_mono : ∀ (pa : List Arc) (x y : ℕ), Chain x pa y → (∀ a ∈ pa, a.1 < a.2.1) →
    (∀ a ∈ pa, x ≤ a.1) ∧ pa.Pairwise (fun a b => a.1 < b.1) := by
  intro pa
  induction pa with
  | nil => intro x y _ _; simp
  | cons a pa ih =>
    intro x y h hlt
    obtain ⟨hx, h'⟩ := h
    obtain ⟨h1, h2⟩ := ih _ _ h' (fun b hb => hlt b (by simp [hb]))
    have ha := hlt a (by simp)
    refine ⟨fun b hb => ?_, List.pairwise_cons.2 ⟨fun b hb => by have := h1 b hb; omega, h2⟩⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · omega
    · have := h1 b hb; omega
theorem chain_nodup {pa : List Arc} {x y : ℕ} (h : Chain x pa y) (hlt : ∀ a ∈ pa, a.1 < a.2.1) :
    pa.Nodup :=
  (chain_mono pa x y h hlt).2.imp fun h e => by rw [e] at h; exact lt_irrefl _ h
theorem sum_ite_one {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map fun a => if p a then (1 : ℝ) else 0).sum = (l.filter fun a => decide (p a)).length := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [List.filter_cons, h, ih]; ring
theorem sum_ind (G pa : List Arc) (hG : G.Nodup) (hpa : pa.Nodup) (hsub : ∀ a ∈ pa, a ∈ G)
    (q : Arc → Bool) :
    ((G.filter q).map fun a => (((if a ∈ pa then 1 else 0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))).sum =
      (pa.filter q).length := by
  have e : ((G.filter q).map fun a => (((if a ∈ pa then 1 else 0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) =
      (G.filter q).map fun a => if a ∈ pa then (1 : ℝ) else 0 := by
    refine List.map_congr_left (fun a _ => ?_); split_ifs <;> simp
  rw [e, sum_ite_one]
  congr 1
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup ((hG.filter _).filter _) (hpa.filter _)]
  intro a
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨hsub a h1, h2⟩, h1⟩
theorem path_flow (G pa : List Arc) (top : ℕ) (hG : G.Nodup) (hlt : ∀ a ∈ G, a.1 < a.2.1)
    (hsub : ∀ a ∈ pa, a ∈ G) (hch : Chain 0 pa top) (htop0 : top ≠ 0)
    (htop : ∀ ws : List (ℕ × ℕ), ws.length = G.length → topNode (withW G ws) = top) :
    let g := G.map fun a => if a ∈ pa then 1 else 0
    g.length = G.length ∧ FlowOK (withW G (g.map fun x => (x, 1))) ∧
      outW (withW G (g.map fun x => (x, 1))) 0 = 1 ∧
      ∀ j, labW (withW G (g.map fun x => (x, 1))) j = (pa.filter fun a => a.2.2 == some j).length := by
  intro g
  have hpa : pa.Nodup := chain_nodup hch (fun a ha => hlt a (hsub a ha))
  have hW : withW G (g.map fun x => (x, 1)) =
      G.map fun a => (a.1, a.2.1, a.2.2, ((if a ∈ pa then 1 else 0 : ℕ), 1)) := withW_map G _
  have hgen : ∀ (p : WArc → Bool) (q : Arc → Bool), (∀ a : Arc, p (a.1, a.2.1, a.2.2,
      ((if a ∈ pa then 1 else 0 : ℕ), 1)) = q a) →
      (((withW G (g.map fun x => (x, 1))).filter p).map wOf).sum = (pa.filter q).length := by
    intro p q hpq
    rw [hW, List.filter_map, List.map_map]
    have : (G.filter (p ∘ fun a => (a.1, a.2.1, a.2.2, ((if a ∈ pa then 1 else 0 : ℕ), 1)))) =
        G.filter q := by
      congr 1; funext a; exact hpq a
    rw [this, ← sum_ind G pa hG hpa hsub q]
    rfl
  have hlen : (g.map fun x => (x, 1)).length = G.length := by simp [g]
  refine ⟨by simp [g], ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hW]; intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact hlt b hb
  · intro v hv0 hvt
    rw [htop _ hlen] at hvt
    unfold inW outW
    rw [hgen (fun a => a.2.1 == v) (fun a => a.2.1 == v) (fun _ => rfl),
      hgen (fun a => a.1 == v) (fun a => a.1 == v) (fun _ => rfl)]
    have := chain_count pa 0 top hch v
    simp only [hvt, hv0, if_false] at this
    exact_mod_cast this.symm
  · unfold outW
    rw [hgen (fun a => a.1 == 0) (fun a => a.1 == 0) (fun _ => rfl)]
    have := chain_count pa 0 top hch 0
    have h0 : (pa.filter fun a => a.2.1 == 0).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro a ha h; simp only [beq_iff_eq] at h; have := hlt a (hsub a ha); omega
    simp only [Ne.symm htop0, if_false, if_true, h0] at this
    exact_mod_cast this
  · intro j
    unfold labW
    exact hgen (fun a => a.2.2.1 == some j) (fun a => a.2.2 == some j) (fun _ => rfl)
theorem filter_label_count (pa : List Arc) (j : ℕ) :
    (pa.filter fun a => a.2.2 == some j).length = (labs pa).count j := by
  induction pa with
  | nil => rfl
  | cons a pa ih =>
    rcases a with ⟨x, y, o⟩
    rcases o with _ | o
    · simpa [labs] using ih
    · by_cases h : o = j
      · subst h; simp [labs, List.filter_cons, List.count_cons] at ih ⊢; rw [ih]
      · simp [labs, List.filter_cons, List.count_cons, h] at ih ⊢; rw [ih]
end CoordBoundaries.Throughput.M2.DAG
end


