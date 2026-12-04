-- Prove2me | solution 1 for SymNormLoad.Supplement.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:26:54.168729+00:00
-- url     : https://prove2.me/submissions/4147aa57-ba0e-4837-97e5-3d0e7b0340a1

import Mathlib
import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_42.hex_30.Def_SymNormLoad_loadVec
import Definitions.hex_64.hex_4e.Def_SymNormLoad_OnlineAlgorithm
import Definitions.hex_9e.hex_0c.Def_SymNormLoad_Supplement_relatedTimes
import Definitions.hex_86.hex_26.Def_SymNormLoad_Supplement_IsRandCompetitiveRelated

section
open MeasureTheory

namespace SymNormLoad.Dev.T41

/-! ## Part A: the recursive allocation game -/

/-- Coordinates of the depth-`d` game. -/
abbrev Co (d : ℕ) := Fin d → Fin 4
/-- Requests of the depth-`d` game. -/
abbrev Rq (d : ℕ) := Fin d → Fin 3

/-- Which part of `{ {1,2}, {3}, {4} }` a symbol belongs to. -/
def part : Fin 4 → Fin 3 := ![0, 0, 1, 2]

/-- The request containing a coordinate. -/
def ty {d : ℕ} (w : Co d) : Rq d := fun i => part (w i)

lemma ty_cons {d : ℕ} (a : Fin 4) (w : Co d) :
    ty (Fin.cons a w : Co (d+1)) = Fin.cons (part a) (ty w) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [ty]
  · intro j; simp [ty]

lemma sum_cons {d : ℕ} (f : Co (d+1) → ℝ) :
    ∑ w, f w = ∑ a : Fin 4, ∑ w : Co d, f (Fin.cons a w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Fin 4)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The recursive norm. -/
def F : (d : ℕ) → (Co d → ℝ) → ℝ
  | 0, z => |z default|
  | d+1, z => max (F d (fun w => z (Fin.cons 0 w)) + F d (fun w => z (Fin.cons 2 w)))
      (F d (fun w => z (Fin.cons 1 w)) + F d (fun w => z (Fin.cons 3 w)))

lemma F_nonneg : ∀ (d : ℕ) (z : Co d → ℝ), 0 ≤ F d z
  | 0, z => abs_nonneg _
  | d+1, z => le_max_of_le_left (add_nonneg (F_nonneg d _) (F_nonneg d _))

lemma F_add : ∀ (d : ℕ) (y z : Co d → ℝ), F d (y + z) ≤ F d y + F d z
  | 0, y, z => abs_add_le _ _
  | d+1, y, z => by
    have h : ∀ a b : Fin 4, F d (fun w => (y+z) (Fin.cons a w)) + F d (fun w => (y+z) (Fin.cons b w))
        ≤ (F d (fun w => y (Fin.cons a w)) + F d (fun w => y (Fin.cons b w)))
          + (F d (fun w => z (Fin.cons a w)) + F d (fun w => z (Fin.cons b w))) := by
      intro a b
      have h1 := F_add d (fun w => y (Fin.cons a w)) (fun w => z (Fin.cons a w))
      have h2 := F_add d (fun w => y (Fin.cons b w)) (fun w => z (Fin.cons b w))
      have e : ∀ c : Fin 4, (fun w : Co d => (y+z) (Fin.cons c w))
          = (fun w => y (Fin.cons c w)) + (fun w => z (Fin.cons c w)) := fun c => rfl
      rw [e a, e b]; linarith
    simp only [F]
    refine max_le ?_ ?_
    · refine (h 0 2).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · refine (h 1 3).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

lemma F_smul : ∀ (d : ℕ) (c : ℝ) (z : Co d → ℝ), F d (c • z) = |c| * F d z
  | 0, c, z => by simp [F, abs_mul]
  | d+1, c, z => by
    have e : ∀ a : Fin 4, (fun w : Co d => (c • z) (Fin.cons a w))
        = c • (fun w => z (Fin.cons a w)) := fun a => rfl
    simp only [F, e, F_smul d c]
    rw [mul_max_of_nonneg _ _ (abs_nonneg c), mul_add, mul_add]

lemma F_mono : ∀ (d : ℕ) (y z : Co d → ℝ), (∀ w, 0 ≤ y w) → (∀ w, y w ≤ z w) → F d y ≤ F d z
  | 0, y, z, h0, h => by
    simp only [F]
    rw [abs_of_nonneg (h0 _), abs_of_nonneg ((h0 _).trans (h _))]
    exact h _
  | d+1, y, z, h0, h => by
    have e : ∀ a : Fin 4, F d (fun w => y (Fin.cons a w)) ≤ F d (fun w => z (Fin.cons a w)) :=
      fun a => F_mono d _ _ (fun w => h0 _) (fun w => h _)
    simp only [F]
    exact max_le_max (add_le_add (e 0) (e 2)) (add_le_add (e 1) (e 3))

lemma F_coord : ∀ (d : ℕ) (z : Co d → ℝ) (w : Co d), |z w| ≤ F d z
  | 0, z, w => by
    have : w = default := Subsingleton.elim _ _
    simp [F, this]
  | d+1, z, w => by
    have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    have h := F_coord d (fun v => z (Fin.cons (w 0) v)) (Fin.tail w)
    rw [← hw] at h
    refine h.trans ?_
    simp only [F]
    have n := fun a : Fin 4 => F_nonneg d (fun v => z (Fin.cons a v))
    generalize w 0 = a
    fin_cases a
    · exact le_max_of_le_left (le_add_of_nonneg_right (n 2))
    · exact le_max_of_le_right (le_add_of_nonneg_right (n 3))
    · exact le_max_of_le_left (le_add_of_nonneg_left (n 0))
    · exact le_max_of_le_right (le_add_of_nonneg_left (n 1))

lemma F_le_sum : ∀ (d : ℕ) (z : Co d → ℝ), F d z ≤ ∑ w, |z w|
  | 0, z => by
    refine Finset.single_le_sum (f := fun w : Co 0 => |z w|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)
  | d+1, z => by
    rw [sum_cons (fun w => |z w|), Fin.sum_univ_four]
    have h := fun a : Fin 4 => F_le_sum d (fun w => z (Fin.cons a w))
    have n : ∀ a : Fin 4, 0 ≤ ∑ w : Co d, |z (Fin.cons a w)| :=
      fun a => Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    simp only [F]
    refine max_le ?_ ?_
    · linarith [h 0, h 2, n 1, n 3]
    · linarith [h 1, h 3, n 0, n 2]

/-- The sequence built from two shorter ones and a coin. -/
def sq {d : ℕ} (I J : List (Rq d)) (K : Fin 2) : List (Rq (d+1)) :=
  I.map (fun r => Fin.cons 0 r) ++ J.map (fun r => Fin.cons K.succ r)

/-- Support of the request distribution. -/
def Supp : (d : ℕ) → List (Rq d) → Prop
  | 0, l => l = [default]
  | d+1, l => ∃ I J K, Supp d I ∧ Supp d J ∧ l = sq I J K

/-- Expectation over the request distribution. -/
noncomputable def Av : (d : ℕ) → (List (Rq d) → ℝ) → ℝ
  | 0, f => f [default]
  | d+1, f => Av d (fun I => Av d (fun J => (f (sq I J 0) + f (sq I J 1)) / 2))

lemma Av_le : ∀ (d : ℕ) (f g : List (Rq d) → ℝ), (∀ l, Supp d l → f l ≤ g l) → Av d f ≤ Av d g
  | 0, f, g, h => h _ rfl
  | d+1, f, g, h => by
    simp only [Av]
    refine Av_le d _ _ (fun I hI => Av_le d _ _ (fun J hJ => ?_))
    have h0 := h _ ⟨I, J, 0, hI, hJ, rfl⟩
    have h1 := h _ ⟨I, J, 1, hI, hJ, rfl⟩
    linarith

lemma Av_const : ∀ (d : ℕ) (c : ℝ), Av d (fun _ => c) = c
  | 0, c => rfl
  | d+1, c => by
    simp only [Av]
    have : (c + c) / 2 = c := by ring
    rw [this, Av_const d c, Av_const d c]

lemma Av_add : ∀ (d : ℕ) (f g : List (Rq d) → ℝ),
    Av d (fun l => f l + g l) = Av d f + Av d g
  | 0, f, g => rfl
  | d+1, f, g => by
    simp only [Av]
    rw [← Av_add d]
    congr 1; funext I
    rw [← Av_add d]
    congr 1; funext J
    ring

lemma Av_mul : ∀ (d : ℕ) (c : ℝ) (f : List (Rq d) → ℝ),
    Av d (fun l => c * f l) = c * Av d f
  | 0, c, f => rfl
  | d+1, c, f => by
    simp only [Av]
    rw [← Av_mul d]
    congr 1; funext I
    rw [← Av_mul d]
    congr 1; funext J
    ring

lemma Av_integral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) :
    ∀ (d : ℕ) (h : List (Rq d) → Ω → ℝ), (∀ l, Integrable (h l) μ) →
      Integrable (fun ω => Av d (fun l => h l ω)) μ ∧
      ∫ ω, Av d (fun l => h l ω) ∂μ = Av d (fun l => ∫ ω, h l ω ∂μ)
  | 0, h, hi => ⟨hi _, rfl⟩
  | d+1, h, hi => by
    have inner : ∀ I : List (Rq d),
        Integrable (fun ω => Av d (fun J => (h (sq I J 0) ω + h (sq I J 1) ω) / 2)) μ ∧
        ∫ ω, Av d (fun J => (h (sq I J 0) ω + h (sq I J 1) ω) / 2) ∂μ
          = Av d (fun J => ∫ ω, (h (sq I J 0) ω + h (sq I J 1) ω) / 2 ∂μ) :=
      fun I => Av_integral μ d (fun J ω => (h (sq I J 0) ω + h (sq I J 1) ω) / 2)
        (fun J => ((hi _).add (hi _)).div_const 2)
    have outer := Av_integral μ d
      (fun I ω => Av d (fun J => (h (sq I J 0) ω + h (sq I J 1) ω) / 2)) (fun I => (inner I).1)
    refine ⟨outer.1, ?_⟩
    simp only [Av]
    rw [outer.2]
    congr 1; funext I
    rw [(inner I).2]
    congr 1; funext J
    rw [integral_div, integral_add (hi _) (hi _)]

lemma cons_inj_right {d : ℕ} (a : Fin 3) : Function.Injective (fun r : Rq d => (Fin.cons a r : Rq (d+1))) :=
  Fin.cons_right_injective (α := fun _ : Fin (d+1) => Fin 3) a

lemma Supp_props : ∀ (d : ℕ) (l : List (Rq d)), Supp d l → l.length = 2^d ∧ l.Nodup
  | 0, l, h => by
    simp only [Supp] at h
    subst h; simp
  | d+1, l, h => by
    obtain ⟨I, J, K, hI, hJ, rfl⟩ := h
    have pI := Supp_props d I hI
    have pJ := Supp_props d J hJ
    refine ⟨?_, ?_⟩
    · simp [sq, pI.1, pJ.1, pow_succ]; ring
    · unfold sq
      refine List.Nodup.append (pI.2.map (cons_inj_right _)) (pJ.2.map (cons_inj_right _)) ?_
      intro x hx hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hy
      have := congrFun hb 0
      simp only [Fin.cons_zero] at this
      exact Fin.succ_ne_zero K this

open Classical in
/-- Indicator vector of a list of coordinates. -/
noncomputable def ind {d : ℕ} (s : List (Co d)) : Co d → ℝ := fun w => if w ∈ s then 1 else 0

lemma ind_nil {d : ℕ} : F d (ind ([] : List (Co d))) ≤ 0 := by
  refine (F_le_sum d _).trans (le_of_eq (Finset.sum_eq_zero (fun w _ => ?_)))
  simp [ind]

/-- Offline bound (Lemma 4.2). -/
lemma offline : ∀ (d : ℕ) (l : List (Rq d)), Supp d l →
    ∃ pick : Rq d → Co d, (∀ r, ty (pick r) = r) ∧ F d (ind (l.map pick)) ≤ 1
  | 0, l, h => by
    refine ⟨fun _ => default, fun r => Subsingleton.elim _ _, ?_⟩
    simp only [Supp] at h
    subst h
    simp [F, ind]
  | d+1, l, h => by
    obtain ⟨I, J, K, hI, hJ, rfl⟩ := h
    obtain ⟨pI, tI, fI⟩ := offline d I hI
    obtain ⟨pJ, tJ, fJ⟩ := offline d J hJ
    let bl : Fin 3 → Fin 4 := ![if K = 0 then 1 else 0, 2, 3]
    have hbl : ∀ u, part (bl u) = u := by
      intro u
      fin_cases u <;> simp [bl, part]
      split <;> rfl
    let pick : Rq (d+1) → Co (d+1) := fun r =>
      Fin.cons (bl (r 0)) (if r 0 = 0 then pI (Fin.tail r) else pJ (Fin.tail r))
    refine ⟨pick, ?_, ?_⟩
    · intro r
      simp only [pick]
      rw [ty_cons, hbl]
      have : ty (if r 0 = 0 then pI (Fin.tail r) else pJ (Fin.tail r)) = Fin.tail r := by
        split
        · exact tI _
        · exact tJ _
      rw [this, Fin.cons_self_tail]
    · have hs : (sq I J K).map pick
          = (I.map pI).map (fun w => Fin.cons (bl 0) w)
            ++ (J.map pJ).map (fun w => Fin.cons (bl K.succ) w) := by
        simp only [sq, List.map_append, List.map_map]
        congr 1
      have hne : bl 0 ≠ bl K.succ := by
        intro e
        have := congrArg part e
        rw [hbl, hbl] at this
        exact Fin.succ_ne_zero K this.symm
      have blk : ∀ a : Fin 4, (fun w => ind ((sq I J K).map pick) (Fin.cons a w))
          = if a = bl 0 then ind (I.map pI) else if a = bl K.succ then ind (J.map pJ)
              else ind [] := by
        intro a
        have mem : ∀ (b : Fin 4) (s : List (Co d)) (w : Co d),
            (Fin.cons a w : Co (d+1)) ∈ s.map (fun v => Fin.cons b v) ↔ a = b ∧ w ∈ s := by
          intro b s w
          simp only [List.mem_map, Fin.cons_inj]
          constructor
          · rintro ⟨v, hv, h1, h2⟩; exact ⟨h1.symm, h2 ▸ hv⟩
          · rintro ⟨h1, h2⟩; exact ⟨w, h2, h1.symm, rfl⟩
        funext w
        rw [hs]
        by_cases h0 : a = bl 0
        · rw [if_pos h0]
          simp only [ind, List.mem_append, mem]
          refine if_congr ?_ rfl rfl
          simp [h0, hne]
        · rw [if_neg h0]
          by_cases h1 : a = bl K.succ
          · rw [if_pos h1]
            simp only [ind, List.mem_append, mem]
            refine if_congr ?_ rfl rfl
            simp [h1, Ne.symm hne]
          · rw [if_neg h1]
            simp only [ind, List.mem_append, mem]
            refine if_congr ?_ rfl rfl
            simp [h0, h1]
      have n0 : F d (ind ([] : List (Co d))) = 0 := le_antisymm ind_nil (F_nonneg _ _)
      simp only [F, blk]
      have K2 : K = 0 ∨ K = 1 := by omega
      rcases K2 with rfl | rfl
      · have a1 : bl 0 = 1 := by simp [bl]
        have a2 : bl (Fin.succ (0 : Fin 2)) = 2 := by simp [bl]
        rw [a1, a2]
        simp only [show ((0 : Fin 4) = 1) = False by decide,
          show ((0 : Fin 4) = 2) = False by decide, show ((2 : Fin 4) = 1) = False by decide,
          show ((3 : Fin 4) = 1) = False by decide, show ((3 : Fin 4) = 2) = False by decide,
          show ((1 : Fin 4) = 2) = False by decide, if_true, if_false, n0, zero_add, add_zero]
        exact max_le fJ fI
      · have a1 : bl 0 = 0 := by simp [bl]
        have a2 : bl (Fin.succ (1 : Fin 2)) = 3 := by simp [bl]
        rw [a1, a2]
        simp only [show ((1 : Fin 4) = 0) = False by decide,
          show ((2 : Fin 4) = 0) = False by decide, show ((3 : Fin 4) = 0) = False by decide,
          show ((0 : Fin 4) = 3) = False by decide, show ((1 : Fin 4) = 3) = False by decide,
          show ((2 : Fin 4) = 3) = False by decide, if_true, if_false, n0, zero_add, add_zero]
        exact max_le fI fJ

/-- A valid online allocation rule: given the requests so far, allocate the last one. -/
def Valid {d : ℕ} (alg : List (Rq d) → Co d → ℝ) : Prop :=
  ∀ (l : List (Rq d)) (r : Rq d), (∀ w, 0 ≤ alg (l ++ [r]) w) ∧
    (∀ w, ty w ≠ r → alg (l ++ [r]) w = 0) ∧ ∑ w, alg (l ++ [r]) w = 1

/-- Final allocation. -/
def fin {α β : Type} (alg : List α → β → ℝ) (l : List α) : β → ℝ :=
  fun w => ∑ k ∈ Finset.range l.length, alg (l.take (k+1)) w

lemma take_succ_eq {α : Type} (l : List α) (k : ℕ) (hk : k < l.length) :
    l.take (k+1) = l.take k ++ [l[k]] := by
  rw [List.take_succ_eq_append_getElem hk]

lemma fin_append {α β : Type} (alg : List α → β → ℝ) (a b : List α) (w : β) :
    fin alg (a ++ b) w = fin alg a w + fin (fun p => alg (a ++ p)) b w := by
  unfold fin
  rw [List.length_append, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k < a.length := Finset.mem_range.mp hk
    rw [List.take_append_of_le_length (by omega)]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [add_assoc, List.take_length_add_append]

lemma fin_map {α α' β : Type} (alg : List α' → β → ℝ) (f : α → α') (l : List α)
    (w : β) : fin alg (l.map f) w = fin (fun p => alg (p.map f)) l w := by
  unfold fin
  rw [List.length_map]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [List.map_take]

lemma fin_zero {α β : Type} (alg : List α → β → ℝ) (l : List α) (w : β)
    (h : ∀ k < l.length, alg (l.take (k+1)) w = 0) : fin alg l w = 0 :=
  Finset.sum_eq_zero (fun k hk => h k (Finset.mem_range.mp hk))

lemma part0 : part 0 = 0 := rfl
lemma part1 : part 1 = 0 := rfl

/-- Online lower bound (Lemma 4.3). -/
lemma online : ∀ (d : ℕ) (alg : List (Rq d) → Co d → ℝ), Valid alg →
    (3/2 : ℝ)^d ≤ Av d (fun l => F d (fin alg l))
  | 0, alg, hv => by
    have h := (hv [] default).2.2
    simp only [List.nil_append] at h
    have one : ∀ w : Co 0, alg [default] w = 1 := by
      intro w
      rw [← h]
      exact (Finset.sum_eq_single w (fun b _ hb => absurd (Subsingleton.elim b w) hb)
        (fun hn => absurd (Finset.mem_univ w) hn)).symm
    have e : ∀ w : Co 0, fin alg [(default : Rq 0)] w = 1 := by
      intro w
      simpa [fin] using one w
    simp only [pow_zero, Av, F, e, abs_one, le_refl]
  | d+1, alg, hv => by
    let blk : Fin 3 → Fin 4 := ![0, 2, 3]
    have hblk : ∀ u, part (blk u) = u := by
      intro u; fin_cases u <;> rfl
    let alg1 : List (Rq d) → Co d → ℝ := fun p w =>
      alg (p.map (fun r => Fin.cons 0 r)) (Fin.cons 0 w)
        + alg (p.map (fun r => Fin.cons 0 r)) (Fin.cons 1 w)
    let alg2 : List (Rq d) → Fin 2 → List (Rq d) → Co d → ℝ := fun I K p w =>
      alg (I.map (fun r => Fin.cons 0 r) ++ p.map (fun r => Fin.cons K.succ r))
        (Fin.cons (blk K.succ) w)
    have zero_of : ∀ (q : List (Rq (d+1))) (u : Fin 3) (r : Rq d) (a : Fin 4) (w : Co d),
        part a ≠ u → alg (q ++ [Fin.cons u r]) (Fin.cons a w) = 0 := by
      intro q u r a w hne
      refine (hv q (Fin.cons u r)).2.1 _ (fun e => hne ?_)
      rw [ty_cons] at e
      exact (Fin.cons_inj.mp e).1
    have sum_block : ∀ (q : List (Rq (d+1))) (u : Fin 3) (r : Rq d),
        ∑ a : Fin 4, (if part a = u then ∑ w : Co d, alg (q ++ [Fin.cons u r]) (Fin.cons a w)
          else 0) = 1 := by
      intro q u r
      rw [← (hv q (Fin.cons u r)).2.2]
      conv_rhs => rw [sum_cons]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split
      · rfl
      · next h => exact (Finset.sum_eq_zero (fun w _ => zero_of q u r a w h)).symm
    have v1 : Valid alg1 := by
      intro l r
      have e : (l ++ [r]).map (fun r => (Fin.cons 0 r : Rq (d+1)))
          = l.map (fun r => Fin.cons 0 r) ++ [Fin.cons 0 r] := by simp
      refine ⟨fun w => ?_, fun w hw => ?_, ?_⟩
      · simp only [alg1, e]
        exact add_nonneg ((hv _ _).1 _) ((hv _ _).1 _)
      · simp only [alg1, e]
        have : ∀ a : Fin 4, part a = 0 →
            alg (l.map (fun r => Fin.cons 0 r) ++ [Fin.cons 0 r]) (Fin.cons a w) = 0 := by
          intro a ha
          refine (hv _ _).2.1 _ (fun e' => hw ?_)
          rw [ty_cons, ha] at e'
          exact (Fin.cons_inj.mp e').2
        rw [this 0 rfl, this 1 rfl, add_zero]
      · have h := sum_block (l.map (fun r => Fin.cons 0 r)) 0 r
        simp only [Fin.sum_univ_four, show part 0 = 0 from rfl, show part 1 = 0 from rfl,
          show part 2 = 1 from rfl, show part 3 = 2 from rfl,
          show ((1 : Fin 3) = 0) = False by decide, show ((2 : Fin 3) = 0) = False by decide,
          if_true, if_false, add_zero] at h
        simp only [alg1, e, Finset.sum_add_distrib]
        exact h
    have v2 : ∀ I K, Valid (alg2 I K) := by
      intro I K l r
      have e : I.map (fun r => (Fin.cons 0 r : Rq (d+1)))
              ++ (l ++ [r]).map (fun r => Fin.cons K.succ r)
          = (I.map (fun r => Fin.cons 0 r) ++ l.map (fun r => Fin.cons K.succ r))
              ++ [Fin.cons K.succ r] := by simp
      refine ⟨fun w => ?_, fun w hw => ?_, ?_⟩
      · simp only [alg2, e]
        exact (hv _ _).1 _
      · simp only [alg2, e]
        refine (hv _ _).2.1 _ (fun e' => hw ?_)
        rw [ty_cons, hblk] at e'
        exact (Fin.cons_inj.mp e').2
      · have h := sum_block (I.map (fun r => Fin.cons 0 r) ++ l.map (fun r => Fin.cons K.succ r))
          K.succ r
        have K2 : K = 0 ∨ K = 1 := by omega
        simp only [alg2, e]
        rcases K2 with rfl | rfl
        · simp only [Fin.sum_univ_four, show part 0 = 0 from rfl, show part 1 = 0 from rfl,
            show part 2 = 1 from rfl, show part 3 = 2 from rfl,
            show (Fin.succ (0 : Fin 2)) = (1 : Fin 3) from rfl,
            show ((0 : Fin 3) = 1) = False by decide, show ((2 : Fin 3) = 1) = False by decide,
            if_true, if_false, add_zero, zero_add] at h
          exact h
        · simp only [Fin.sum_univ_four, show part 0 = 0 from rfl, show part 1 = 0 from rfl,
            show part 2 = 1 from rfl, show part 3 = 2 from rfl,
            show (Fin.succ (1 : Fin 2)) = (2 : Fin 3) from rfl,
            show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 2) = False by decide,
            if_true, if_false, add_zero, zero_add] at h
          exact h
    -- the key inequality for one pair of sequences
    have key : ∀ I J : List (Rq d),
        F d (fin alg1 I) / 2 + (F d (fin (alg2 I 0) J) + F d (fin (alg2 I 1) J)) / 2
          ≤ (F (d+1) (fin alg (sq I J 0)) + F (d+1) (fin alg (sq I J 1))) / 2 := by
      intro I J
      let A : Fin 4 → Co d → ℝ := fun a w =>
        fin alg (I.map (fun r => Fin.cons 0 r)) (Fin.cons a w)
      have dec : ∀ (K : Fin 2) (a : Fin 4) (w : Co d), fin alg (sq I J K) (Fin.cons a w)
          = A a w + fin (fun p => alg (I.map (fun r => Fin.cons 0 r)
              ++ p.map (fun r => Fin.cons K.succ r))) J (Fin.cons a w) := by
        intro K a w
        unfold sq
        rw [fin_append]
        congr 1
        exact fin_map _ _ _ _
      have first : ∀ (a : Fin 4) (w : Co d), part a ≠ 0 → A a w = 0 := by
        intro a w ha
        refine fin_zero _ _ _ (fun k hk => ?_)
        rw [take_succ_eq _ _ hk, List.getElem_map]
        exact zero_of _ _ _ _ _ ha
      have second : ∀ (K : Fin 2) (a : Fin 4) (w : Co d), part a ≠ K.succ →
          fin (fun p => alg (I.map (fun r => Fin.cons 0 r)
              ++ p.map (fun r => Fin.cons K.succ r))) J (Fin.cons a w) = 0 := by
        intro K a w ha
        refine fin_zero _ _ _ (fun k hk => ?_)
        rw [take_succ_eq _ _ hk, List.map_append, List.map_singleton, ← List.append_assoc]
        exact zero_of _ _ _ _ _ ha
      have sum01 : fin alg1 I = A 0 + A 1 := by
        funext w
        simp only [Pi.add_apply, A, fin_map]
        simp only [fin, alg1, Finset.sum_add_distrib]
      have b0 : ∀ K : Fin 2, (fun w => fin alg (sq I J K) (Fin.cons (if K = 0 then 0 else 1) w))
          = A (if K = 0 then 0 else 1) := by
        intro K
        funext w
        rw [dec, second, add_zero]
        have K2 : K = 0 ∨ K = 1 := by omega
        rcases K2 with rfl | rfl <;> simp [part0, part1] <;> decide
      have b2 : ∀ K : Fin 2, (fun w => fin alg (sq I J K) (Fin.cons (blk K.succ) w))
          = fin (alg2 I K) J := by
        intro K
        funext w
        rw [dec, first _ _ (by rw [hblk]; exact Fin.succ_ne_zero K), zero_add]
        rfl
      have l0 : F d (A 0) + F d (fin (alg2 I 0) J) ≤ F (d+1) (fin alg (sq I J 0)) := by
        have h0 := b0 0
        have h2 := b2 0
        simp only [if_true] at h0
        rw [show blk (Fin.succ (0 : Fin 2)) = 2 from rfl] at h2
        rw [← h0, ← h2]
        exact le_max_left _ _
      have l1 : F d (A 1) + F d (fin (alg2 I 1) J) ≤ F (d+1) (fin alg (sq I J 1)) := by
        have h0 := b0 1
        have h2 := b2 1
        simp only [show ((1 : Fin 2) = 0) = False by decide, if_false] at h0
        rw [show blk (Fin.succ (1 : Fin 2)) = 3 from rfl] at h2
        rw [← h0, ← h2]
        exact le_max_right _ _
      have tri := F_add d (A 0) (A 1)
      rw [← sum01] at tri
      linarith
    have ih1 := online d alg1 v1
    have ih2 : ∀ I, (3/2 : ℝ)^d ≤ Av d (fun J =>
        (F d (fin (alg2 I 0) J) + F d (fin (alg2 I 1) J)) / 2) := by
      intro I
      have e : (fun J => (F d (fin (alg2 I 0) J) + F d (fin (alg2 I 1) J)) / 2)
          = fun J => (1/2) * (F d (fin (alg2 I 0) J) + F d (fin (alg2 I 1) J)) := by
        funext J; ring
      rw [e, Av_mul, Av_add]
      have a := online d (alg2 I 0) (v2 I 0)
      have b := online d (alg2 I 1) (v2 I 1)
      linarith
    have step : ∀ I, (1/2) * F d (fin alg1 I) + (3/2 : ℝ)^d
        ≤ Av d (fun J => (F (d+1) (fin alg (sq I J 0)) + F (d+1) (fin alg (sq I J 1))) / 2) := by
      intro I
      have h := Av_le d _ _ (fun J (_ : Supp d J) => key I J)
      rw [Av_add, Av_const] at h
      have := ih2 I
      linarith
    have h := Av_le d _ _ (fun I (_ : Supp d I) => step I)
    rw [Av_add, Av_mul, Av_const] at h
    simp only [Av]
    refine le_trans ?_ h
    rw [pow_succ]
    linarith

/-! ## Part B: the related-machine instance -/

section Inst
variable (d : ℕ)

/-- Number of groups. -/
abbrev R : ℕ := 4^d
/-- The base `B = 64 R²`. -/
abbrev Bn : ℕ := 64 * (R d)^2

/-- Index of a request type. -/
noncomputable def kap : Rq d ≃ Fin (3^d) := Fintype.equivFinOfCardEq (by simp)

noncomputable def e0 : Fin (R d) ≃ Co d := (Fintype.equivFinOfCardEq (by simp [R])).symm

/-- Group numbering: coordinates sorted by request type. -/
noncomputable def en : Fin (R d) ≃ Co d :=
  (Tuple.sort (fun g => kap d (ty (e0 d g)))).trans (e0 d)

/-- Type number of a group. -/
noncomputable def tau (g : Fin (R d)) : ℕ := (kap d (ty (en d g))).val

lemma tau_mono : Monotone (tau d) := by
  intro a b h
  exact Tuple.monotone_sort (fun g => kap d (ty (e0 d g))) h

/-- A coordinate of each request. -/
def rep (r : Rq d) : Co d := fun i => ![0, 2, 3] (r i)

lemma ty_rep (r : Rq d) : ty (rep d r) = r := by
  funext i
  have : ∀ u : Fin 3, part (![0, 2, 3] u) = u := by
    intro u; fin_cases u <;> rfl
  exact this (r i)

lemma tau_surj (k : ℕ) (hk : k < 3^d) : ∃ g : Fin (R d), tau d g = k := by
  refine ⟨(en d).symm (rep d ((kap d).symm ⟨k, hk⟩)), ?_⟩
  unfold tau
  rw [Equiv.apply_symm_apply, ty_rep, Equiv.apply_symm_apply]

lemma tau_lt (g : Fin (R d)) : tau d g < 3^d := (kap d (ty (en d g))).isLt

lemma tau_diff (g h : Fin (R d)) (hgh : g ≤ h) : tau d h - tau d g ≤ h.val - g.val := by
  have key : Finset.Ioc (tau d g) (tau d h) ⊆ (Finset.Ioc g h).image (tau d) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    obtain ⟨x, hx⟩ := tau_surj d k (lt_of_le_of_lt hk.2 (tau_lt d h))
    rw [Finset.mem_image]
    by_cases h1 : x ≤ g
    · have := tau_mono d h1; omega
    · by_cases h2 : x ≤ h
      · exact ⟨x, Finset.mem_Ioc.mpr ⟨lt_of_not_ge h1, h2⟩, hx⟩
      · have h3 := tau_mono d (le_of_lt (lt_of_not_ge h2))
        have e : tau d h = k := le_antisymm (by omega) hk.2
        refine ⟨h, Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne hgh ?_, le_refl _⟩, e⟩
        intro c
        rw [c] at hk; omega
  have := (Finset.card_le_card key).trans Finset.card_image_le
  rwa [Nat.card_Ioc, Fin.card_Ioc] at this

/-- Groups of a request. -/
noncomputable def Q (r : Rq d) : Finset (Fin (R d)) := Finset.univ.filter (fun g => ty (en d g) = r)

lemma Q_ne (r : Rq d) : (Q d r).Nonempty :=
  ⟨(en d).symm (rep d r), by simp [Q, ty_rep]⟩

/-- Last group of a request. -/
noncomputable def top_g (r : Rq d) : Fin (R d) := (Q d r).max' (Q_ne d r)

lemma tau_of_mem (r : Rq d) (g : Fin (R d)) : g ∈ Q d r ↔ tau d g = (kap d r).val := by
  simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, tau]
  constructor
  · intro h; rw [h]
  · intro h; exact (kap d).injective (Fin.ext h)

/-- Size of group `g`. -/
abbrev mg (g : Fin (R d)) : ℕ := (Bn d)^(4*(g.val+1))
/-- Number of jobs of a request. -/
noncomputable def nj (r : Rq d) : ℕ := mg d (top_g d r)
/-- Size of the jobs of a request. -/
noncomputable def pj (r : Rq d) : ℝ :=
  (Bn d : ℝ)^((((kap d r).val : ℤ) + 1) - 4 * (((top_g d r).val : ℤ) + 1))
/-- Total number of machines. -/
abbrev Mt : ℕ := ∑ g : Fin (R d), mg d g

noncomputable def mq : Fin (Mt d) ≃ (Σ g : Fin (R d), Fin (mg d g)) := finSigmaFinEquiv.symm

noncomputable def grp (i : Fin (Mt d)) : Fin (R d) := (mq d i).1

noncomputable def sp (g : Fin (R d)) : ℝ :=
  (Bn d : ℝ)^(((tau d g : ℤ) + 1) - 2 * ((g.val : ℤ) + 1))

noncomputable def vv (i : Fin (Mt d)) : ℝ := sp d (grp d i)

lemma Bn_pos : 0 < Bn d := by unfold Bn R; positivity
lemma BR_pos : (0:ℝ) < Bn d := by exact_mod_cast Bn_pos d
lemma BR_one : (1:ℝ) ≤ Bn d := by exact_mod_cast Bn_pos d

lemma sp_pos (g) : 0 < sp d g := zpow_pos (BR_pos d) _
lemma vv_pos (i) : 0 < vv d i := sp_pos d _
lemma pj_pos (r) : 0 < pj d r := zpow_pos (BR_pos d) _
lemma mg_pos (g) : 0 < mg d g := pow_pos (Bn_pos d) _
lemma nj_pos (r) : 0 < nj d r := mg_pos d _

lemma mg_cast (g) : (mg d g : ℝ) = (Bn d : ℝ)^(4 * ((g.val : ℤ) + 1)) := by
  unfold mg
  rw [Nat.cast_pow, ← zpow_natCast]
  congr 1

lemma vol (r) : (nj d r : ℝ) * pj d r = (Bn d : ℝ)^(((kap d r).val : ℤ) + 1) := by
  unfold nj pj
  rw [mg_cast, ← zpow_add₀ (BR_pos d).ne']
  congr 1; ring

/-- The machines of a group. -/
noncomputable def Gm (g : Fin (R d)) : Finset (Fin (Mt d)) := Finset.univ.filter (fun i => grp d i = g)

lemma card_Gm (g) : (Gm d g).card = mg d g := by
  have : Gm d g = Finset.univ.image (fun a : Fin (mg d g) => (mq d).symm ⟨g, a⟩) := by
    ext i
    simp only [Gm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    unfold grp
    constructor
    · intro h
      subst h
      exact ⟨(mq d i).2, by simp⟩
    · rintro ⟨a, rfl⟩; simp
  rw [this, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a b h
  have := (mq d).symm.injective h
  simpa using this

/-- Sum of the `k` largest absolute values. -/
noncomputable def topk {M : ℕ} (k : ℕ) (x : Fin M → ℝ) : ℝ :=
  (Finset.univ.powerset.filter (fun A : Finset (Fin M) => A.card ≤ k)).sup'
    ⟨∅, by simp⟩ (fun A => ∑ i ∈ A, |x i|)

lemma le_topk {M k : ℕ} (x : Fin M → ℝ) (A : Finset (Fin M)) (h : A.card ≤ k) :
    ∑ i ∈ A, |x i| ≤ topk k x :=
  Finset.le_sup' (fun A => ∑ i ∈ A, |x i|)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h⟩)

lemma topk_le {M k : ℕ} (x : Fin M → ℝ) (c : ℝ)
    (h : ∀ A : Finset (Fin M), A.card ≤ k → ∑ i ∈ A, |x i| ≤ c) : topk k x ≤ c :=
  Finset.sup'_le _ _ (fun A hA => h A (Finset.mem_filter.mp hA).2)

lemma topk_nonneg {M k : ℕ} (x : Fin M → ℝ) : 0 ≤ topk k x := by
  have := le_topk (k := k) x ∅ (by simp)
  simpa using this

/-- Scaled top-k sums. -/
noncomputable def Tg (x : Fin (Mt d) → ℝ) (w : Co d) : ℝ :=
  topk (mg d ((en d).symm w)) x / (Bn d : ℝ)^(2 * ((((en d).symm w).val : ℤ) + 1))

noncomputable def Psi (x : Fin (Mt d) → ℝ) : ℝ := F d (Tg d x)

lemma Tg_nonneg (x w) : 0 ≤ Tg d x w :=
  div_nonneg (topk_nonneg x) (zpow_nonneg (BR_pos d).le _)

lemma Psi_norm : IsMonotoneSymmetricNorm (Psi d) := by
  have Bp : ∀ w : Co d, (0:ℝ) < (Bn d : ℝ)^(2 * ((((en d).symm w).val : ℤ) + 1)) :=
    fun w => zpow_pos (BR_pos d) _
  refine ⟨fun x => F_nonneg _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    funext i
    let w : Co d := en d ⟨0, by unfold R; positivity⟩
    have h1 := F_coord d (Tg d x) w
    unfold Psi at hx
    rw [hx, abs_of_nonneg (Tg_nonneg d x w)] at h1
    have h2 : Tg d x w = 0 := le_antisymm h1 (Tg_nonneg d x w)
    unfold Tg at h2
    rw [div_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · have h3 := le_topk (k := mg d ((en d).symm w)) x {i} (by
        rw [Finset.card_singleton]; exact mg_pos d _)
      rw [Finset.sum_singleton, h2] at h3
      simpa using abs_nonpos_iff.mp h3
    · exact absurd h2 (Bp w).ne'
  · intro a x
    have : Tg d (a • x) = |a| • Tg d x := by
      funext w
      have e : ∀ k, topk k (a • x) = |a| * topk k x := by
        intro k
        have s : ∀ A : Finset (Fin (Mt d)), ∑ i ∈ A, |(a • x) i| = |a| * ∑ i ∈ A, |x i| := by
          intro A
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by simp [abs_mul])
        apply le_antisymm
        · refine topk_le _ _ (fun A hA => ?_)
          rw [s]
          exact mul_le_mul_of_nonneg_left (le_topk x A hA) (abs_nonneg a)
        · rcases eq_or_lt_of_le (abs_nonneg a) with h | h
          · rw [← h, zero_mul]; exact topk_nonneg _
          · rw [← le_div_iff₀' h]
            refine topk_le _ _ (fun A hA => ?_)
            rw [le_div_iff₀' h, ← s]
            exact le_topk _ A hA
      unfold Tg
      rw [e, Pi.smul_apply, smul_eq_mul]
      exact mul_div_assoc _ _ _
    unfold Psi
    rw [this, F_smul, abs_abs]
  · intro x y
    unfold Psi
    refine le_trans (F_mono d _ (Tg d x + Tg d y) (Tg_nonneg d _) (fun w => ?_)) (F_add d _ _)
    rw [Pi.add_apply]
    unfold Tg
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Bp w).le
    refine topk_le _ _ (fun A hA => ?_)
    refine le_trans ?_ (add_le_add (le_topk x A hA) (le_topk y A hA))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => abs_add_le _ _)
  · intro σ x
    have e : ∀ (k : ℕ) (σ : Equiv.Perm (Fin (Mt d))) (x : Fin (Mt d) → ℝ),
        topk k (x ∘ σ) ≤ topk k x := by
      intro k σ x
      refine topk_le _ _ (fun A hA => ?_)
      have := le_topk (k := k) x (A.map σ.toEmbedding) (by rwa [Finset.card_map])
      rw [Finset.sum_map] at this
      exact this
    have : Tg d (x ∘ σ) = Tg d x := by
      funext w
      unfold Tg
      congr 1
      refine le_antisymm (e _ σ x) ?_
      have h := e (mg d ((en d).symm w)) σ.symm (x ∘ σ)
      have c : (x ∘ σ) ∘ σ.symm = x := by funext i; simp
      rwa [c] at h
    unfold Psi
    rw [this]
  · intro x y hx hxy
    unfold Psi
    refine F_mono d _ _ (Tg_nonneg d _) (fun w => ?_)
    unfold Tg
    refine div_le_div_of_nonneg_right ?_ (Bp w).le
    refine topk_le _ _ (fun A hA => le_trans ?_ (le_topk y A hA))
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 : 0 ≤ x i := hx i
    rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans (hxy i))]
    exact hxy i

/-! ### Lemma 4.5 -/

/-- Load vector of a schedule given batch by batch. -/
noncomputable def lv (l : List (Rq d)) (μ : ℕ → ℕ → Fin (Mt d)) : Fin (Mt d) → ℝ :=
  fun i => (∑ k ∈ Finset.range l.length, ∑ j ∈ Finset.range (nj d (l.getD k 0)),
    if μ k j = i then pj d (l.getD k 0) else 0) / vv d i

lemma lv_nonneg (l μ i) : 0 ≤ lv d l μ i := by
  refine div_nonneg (Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun j _ => ?_)))
    (vv_pos d i).le
  split
  · exact (pj_pos d _).le
  · exact le_rfl

/-- Number of jobs of batch `k` placed on group `g`. -/
noncomputable def cnt (l : List (Rq d)) (μ : ℕ → ℕ → Fin (Mt d)) (k : ℕ) (g : Fin (R d)) : ℕ :=
  ((Finset.range (nj d (l.getD k 0))).filter (fun j => grp d (μ k j) = g)).card

/-- Volume of a batch on group `g` is at most `Ψ(L) B^{t(g)}`. -/
lemma group_bound (l : List (Rq d)) (μ : ℕ → ℕ → Fin (Mt d)) (g : Fin (R d)) (k : ℕ)
    (hk : k < l.length) :
    (cnt d l μ k g : ℝ) * pj d (l.getD k 0)
      ≤ Psi d (lv d l μ) * (Bn d : ℝ)^((tau d g : ℤ) + 1) := by
  set L := lv d l μ with hL
  have hT : Tg d L (en d g) ≤ Psi d L := by
    have := F_coord d (Tg d L) (en d g)
    rwa [abs_of_nonneg (Tg_nonneg d _ _)] at this
  unfold Tg at hT
  rw [Equiv.symm_apply_apply] at hT
  have B2 : (0:ℝ) < (Bn d : ℝ)^(2 * ((g.val : ℤ) + 1)) := zpow_pos (BR_pos d) _
  rw [div_le_iff₀ B2] at hT
  have h1 : ∑ i ∈ Gm d g, L i ≤ topk (mg d g) L := by
    have := le_topk (k := mg d g) L (Gm d g) (card_Gm d g).le
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl (fun i _ => (abs_of_nonneg (lv_nonneg d _ _ _)).symm)
  have h2 : (cnt d l μ k g : ℝ) * pj d (l.getD k 0) ≤ ∑ i ∈ Gm d g, L i * sp d g := by
    have e : ∀ i ∈ Gm d g, L i * sp d g = ∑ k' ∈ Finset.range l.length,
        ∑ j ∈ Finset.range (nj d (l.getD k' 0)), if μ k' j = i then pj d (l.getD k' 0) else 0 := by
      intro i hi
      have : vv d i = sp d g := by
        unfold vv
        rw [(Finset.mem_filter.mp hi).2]
      rw [hL]; unfold lv
      rw [this, div_mul_cancel₀ _ (sp_pos d g).ne']
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun k' _ => ?_) (Finset.mem_range.mpr hk))
    · rw [Finset.sum_comm]
      unfold cnt
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_ite_eq]
      simp [Gm]
    · refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
      split
      · exact (pj_pos d _).le
      · exact le_rfl
  refine h2.trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (h1.trans hT) (sp_pos d g).le).trans (le_of_eq ?_)
  unfold sp
  rw [mul_assoc, ← zpow_add₀ (BR_pos d).ne']
  congr 2; ring

/-- Number of jobs of batch `k` placed outside its groups. -/
noncomputable def out (l : List (Rq d)) (μ : ℕ → ℕ → Fin (Mt d)) (k : ℕ) : ℕ :=
  ((Finset.range (nj d (l.getD k 0))).filter
    (fun j => grp d (μ k j) ∉ Q d (l.getD k 0))).card

lemma out_bound (l : List (Rq d)) (μ : ℕ → ℕ → Fin (Mt d)) (k : ℕ) (hk : k < l.length) :
    (out d l μ k : ℝ) / nj d (l.getD k 0) ≤ Psi d (lv d l μ) / (16 * R d) := by
  set r := l.getD k 0 with hr
  set L := lv d l μ with hL
  set C := Psi d L with hC
  have C0 : 0 ≤ C := F_nonneg _ _
  have B0 := BR_pos d
  set t : ℤ := ((kap d r).val : ℤ) + 1 with ht
  set J := Finset.range (nj d r) with hJ
  set early := J.filter (fun j => tau d (grp d (μ k j)) < (kap d r).val) with he
  set late := J.filter (fun j => (kap d r).val < tau d (grp d (μ k j))) with hl
  have hsub : out d l μ k ≤ early.card + late.card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_union, he, hl, Finset.mem_filter, Finset.mem_filter]
    have := (tau_of_mem d r (grp d (μ k j))).not.mp hj.2
    rcases lt_or_gt_of_ne this with h | h
    · exact Or.inl ⟨hj.1, h⟩
    · exact Or.inr ⟨hj.1, h⟩
  -- earlier groups
  have Hearly : (early.card : ℝ) * pj d r ≤ (R d : ℝ) * (C * (Bn d : ℝ)^(t - 1)) := by
    have dec : early.card ≤ ∑ g ∈ Finset.univ.filter (fun g => tau d g < (kap d r).val),
        cnt d l μ k g := by
      have : early ⊆ (Finset.univ.filter (fun g => tau d g < (kap d r).val)).biUnion
          (fun g => J.filter (fun j => grp d (μ k j) = g)) := by
        intro j hj
        rw [he, Finset.mem_filter] at hj
        rw [Finset.mem_biUnion]
        exact ⟨grp d (μ k j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩,
          Finset.mem_filter.mpr ⟨hj.1, rfl⟩⟩
      exact le_trans (Finset.card_le_card this) Finset.card_biUnion_le
    have dec' : (early.card : ℝ) * pj d r
        ≤ ∑ g ∈ Finset.univ.filter (fun g => tau d g < (kap d r).val),
          (cnt d l μ k g : ℝ) * pj d r := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast dec) (pj_pos d r).le
    refine dec'.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (C * (Bn d : ℝ)^(t - 1)) (fun g hg => ?_)).trans ?_
    · have h := group_bound d l μ g k hk
      rw [← hr, ← hL, ← hC] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ C0)
      refine zpow_le_zpow_right₀ (BR_one d) ?_
      have := (Finset.mem_filter.mp hg).2
      omega
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg C0 (zpow_nonneg B0.le _))
      have := Finset.card_filter_le (Finset.univ : Finset (Fin (R d)))
        (fun g => tau d g < (kap d r).val)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
  -- later groups
  have Hlate : (late.card : ℝ) * pj d r ≤ C * (Bn d : ℝ)^(t - 1) := by
    set h := top_g d r with hh
    have hmem : h ∈ Q d r := Finset.max'_mem _ _
    have htau : tau d h = (kap d r).val := (tau_of_mem d r h).mp hmem
    set smax : ℝ := (Bn d : ℝ)^(t - 2 * ((h.val : ℤ) + 1) - 1) with hsmax
    have smax0 : 0 < smax := zpow_pos B0 _
    set A := late.image (fun j => μ k j) with hA
    have Acard : A.card ≤ mg d h := by
      refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
      rw [hJ, Finset.card_range]
      exact le_of_eq rfl
    have vsmall : ∀ i ∈ A, vv d i ≤ smax := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      rw [hl, Finset.mem_filter] at hj
      set g := grp d (μ k j) with hg
      unfold vv sp
      rw [← hg]
      refine zpow_le_zpow_right₀ (BR_one d) ?_
      have hlt : h < g := by
        by_contra c
        have := tau_mono d (not_lt.mp c)
        omega
      have hd := tau_diff d h g hlt.le
      have hlt' : h.val < g.val := hlt
      omega
    have h1 : (late.card : ℝ) * pj d r ≤ ∑ i ∈ A, L i * smax := by
      have e : ∀ i ∈ A, ∑ j ∈ late, (if μ k j = i then pj d r else 0) ≤ L i * smax := by
        intro i hi
        have a : ∑ j ∈ late, (if μ k j = i then pj d r else 0) ≤ L i * vv d i := by
          rw [hL]; unfold lv
          rw [div_mul_cancel₀ _ (vv_pos d i).ne']
          have b : ∑ j ∈ late, (if μ k j = i then pj d r else 0)
              ≤ ∑ j ∈ Finset.range (nj d (l.getD k 0)),
                  if μ k j = i then pj d (l.getD k 0) else 0 := by
            rw [← hr]
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j _ _ => ?_)
            split
            · exact (pj_pos d _).le
            · exact le_rfl
          refine b.trans (Finset.single_le_sum
            (f := fun k' => ∑ j ∈ Finset.range (nj d (l.getD k' 0)),
              if μ k' j = i then pj d (l.getD k' 0) else 0)
            (fun k' _ => Finset.sum_nonneg (fun j _ => ?_)) (Finset.mem_range.mpr hk))
          split
          · exact (pj_pos d _).le
          · exact le_rfl
        exact a.trans (mul_le_mul_of_nonneg_left (vsmall i hi) (lv_nonneg d _ _ _))
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum e)
      rw [Finset.sum_comm]
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.sum_ite_eq]
      rw [if_pos (Finset.mem_image_of_mem _ hj)]
    have h2 : ∑ i ∈ A, L i ≤ C * (Bn d : ℝ)^(2 * ((h.val : ℤ) + 1)) := by
      have hT : Tg d L (en d h) ≤ C := by
        have := F_coord d (Tg d L) (en d h)
        rwa [abs_of_nonneg (Tg_nonneg d _ _)] at this
      unfold Tg at hT
      rw [Equiv.symm_apply_apply] at hT
      rw [div_le_iff₀ (zpow_pos B0 _)] at hT
      refine le_trans ?_ hT
      refine le_trans (le_of_eq ?_) (le_topk L A Acard)
      exact Finset.sum_congr rfl (fun i _ => (abs_of_nonneg (lv_nonneg d _ _ _)).symm)
    refine h1.trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right h2 smax0.le).trans (le_of_eq ?_)
    rw [hsmax, mul_assoc, ← zpow_add₀ B0.ne']
    congr 2; ring
  -- combine
  have np : (0:ℝ) < nj d r := by exact_mod_cast nj_pos d r
  have Rp : (0:ℝ) < R d := by unfold R; positivity
  have tot : (out d l μ k : ℝ) * pj d r ≤ ((R d : ℝ) + 1) * (C * (Bn d : ℝ)^(t - 1)) := by
    have : (out d l μ k : ℝ) ≤ early.card + late.card := by exact_mod_cast hsub
    have := mul_le_mul_of_nonneg_right this (pj_pos d r).le
    linarith
  have eB : (Bn d : ℝ)^(t - 1) * (Bn d : ℝ) = (nj d r : ℝ) * pj d r := by
    rw [vol, ← ht, zpow_sub_one₀ B0.ne', inv_mul_cancel_right₀ B0.ne']
  have num : ((R d : ℝ) + 1) * (16 * R d) ≤ (Bn d : ℝ) := by
    have R1 : (1:ℝ) ≤ R d := by
      unfold R; push_cast; exact one_le_pow₀ (by norm_num)
    have : (Bn d : ℝ) = 64 * (R d : ℝ)^2 := by unfold Bn; push_cast; ring
    rw [this]
    nlinarith
  rw [div_le_div_iff₀ np (by positivity)]
  have X0 : 0 ≤ C * (Bn d : ℝ)^(t - 1) := mul_nonneg C0 (zpow_nonneg B0.le _)
  have step : (out d l μ k : ℝ) * (16 * R d) * pj d r ≤ C * (nj d r : ℝ) * pj d r := by
    calc (out d l μ k : ℝ) * (16 * R d) * pj d r
        = ((out d l μ k : ℝ) * pj d r) * (16 * R d) := by ring
      _ ≤ (((R d : ℝ) + 1) * (C * (Bn d : ℝ)^(t - 1))) * (16 * R d) :=
          mul_le_mul_of_nonneg_right tot (by positivity)
      _ = (((R d : ℝ) + 1) * (16 * R d)) * (C * (Bn d : ℝ)^(t - 1)) := by ring
      _ ≤ (Bn d : ℝ) * (C * (Bn d : ℝ)^(t - 1)) := mul_le_mul_of_nonneg_right num X0
      _ = C * ((Bn d : ℝ)^(t - 1) * (Bn d : ℝ)) := by ring
      _ = C * (nj d r : ℝ) * pj d r := by rw [eB]; ring
  exact le_of_mul_le_mul_right step (pj_pos d r)

/-! ### Online schedules (Lemma 4.7) -/

/-- Job sizes of a request sequence. -/
noncomputable def Jb (l : List (Rq d)) : List ℝ :=
  l.flatMap (fun r => List.replicate (nj d r) (pj d r))

lemma Jb_pos (l : List (Rq d)) : ∀ x ∈ Jb d l, 0 < x := by
  intro x hx
  obtain ⟨r, _, h⟩ := List.mem_flatMap.mp hx
  rw [(List.mem_replicate.mp h).2]
  exact pj_pos d r

lemma Mt_pos : 0 < Mt d := by
  have : mg d ⟨0, by unfold R; positivity⟩ ≤ Mt d :=
    Finset.single_le_sum (f := mg d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  exact lt_of_lt_of_le (mg_pos d _) this

/-- The machine chosen by `A` for the last job of the prefix `q`. -/
noncomputable def ch (A : OnlineAlgorithm (Mt d)) (q : List ℝ) : Fin (Mt d) :=
  if h : 0 < q.length then
    A (q.length - 1) (fun k i => q[k.val]'(by have := k.isLt; omega) / vv d i)
  else ⟨0, Mt_pos d⟩

lemma ch_eq (A : OnlineAlgorithm (Mt d)) (q : List ℝ) (n : ℕ) (hq : q.length = n+1) :
    ch d A q = A n (fun k i => q[k.val]'(by have := k.isLt; omega) / vv d i) := by
  unfold ch
  rw [dif_pos (by omega)]
  have : q.length - 1 = n := by omega
  subst this
  rfl

lemma run_eq (A : OnlineAlgorithm (Mt d)) (L : List ℝ) (j : Fin L.length) :
    runAssign A (SymNormLoad.Supplement.relatedTimes (vv d) (fun j : Fin L.length => L[j.val])) j
      = ch d A (L.take (j.val+1)) := by
  have hl : (L.take (j.val+1)).length = j.val + 1 := by
    rw [List.length_take]; have := j.isLt; omega
  rw [ch_eq d A _ j.val hl]
  unfold runAssign
  congr 1
  funext k i
  simp [SymNormLoad.Supplement.relatedTimes]

/-- Load (as volume) of the online run. -/
noncomputable def sched (A : OnlineAlgorithm (Mt d)) (L : List ℝ) (i : Fin (Mt d)) : ℝ :=
  ∑ j ∈ Finset.range L.length, if ch d A (L.take (j+1)) = i then L.getD j 0 else 0

lemma load_run (A : OnlineAlgorithm (Mt d)) (L : List ℝ) (i : Fin (Mt d)) :
    loadVec (SymNormLoad.Supplement.relatedTimes (vv d) (fun j : Fin L.length => L[j.val]))
      (runAssign A (SymNormLoad.Supplement.relatedTimes (vv d) (fun j : Fin L.length => L[j.val]))) i
      = sched d A L i / vv d i := by
  unfold loadVec sched
  rw [Finset.sum_filter, Finset.sum_range, Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [run_eq]
  split
  · simp [SymNormLoad.Supplement.relatedTimes]
  · simp

lemma sched_append (A : OnlineAlgorithm (Mt d)) (L : List ℝ) (n : ℕ) (p : ℝ) (i : Fin (Mt d)) :
    sched d A (L ++ List.replicate n p) i = sched d A L i
      + ∑ j ∈ Finset.range n, if ch d A (L ++ List.replicate (j+1) p) = i then p else 0 := by
  unfold sched
  rw [List.length_append, List.length_replicate, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    rw [List.take_append_of_le_length (by omega), List.getD_append _ _ _ _ hj']
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    have e1 : (L ++ List.replicate n p).take (L.length + j + 1)
        = L ++ List.replicate (j+1) p := by
      rw [add_assoc, List.take_length_add_append, List.take_replicate,
        min_eq_left (by omega)]
    have e2 : (L ++ List.replicate n p).getD (L.length + j) 0 = p := by
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [List.getD_eq_getElem?_getD, hj']
    rw [e1, e2]

/-- The machine of job `j` of batch `k`. -/
noncomputable def mu (A : OnlineAlgorithm (Mt d)) (l : List (Rq d)) (k j : ℕ) : Fin (Mt d) :=
  ch d A (Jb d (l.take k) ++ List.replicate (j+1) (pj d (l.getD k 0)))

lemma sched_Jb (A : OnlineAlgorithm (Mt d)) (l : List (Rq d)) (i : Fin (Mt d)) :
    sched d A (Jb d l) i = ∑ k ∈ Finset.range l.length, ∑ j ∈ Finset.range (nj d (l.getD k 0)),
      if mu d A l k j = i then pj d (l.getD k 0) else 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [sched, Jb]
  | append_singleton l r ih =>
    have e : Jb d (l ++ [r]) = Jb d l ++ List.replicate (nj d r) (pj d r) := by
      simp [Jb, List.flatMap_append]
    have g1 : ∀ k < l.length, (l ++ [r]).getD k 0 = l.getD k 0 :=
      fun k hk => List.getD_append _ _ _ _ hk
    have g2 : (l ++ [r]).getD l.length 0 = r := by
      rw [List.getD_append_right _ _ _ _ le_rfl]; simp
    rw [e, sched_append, ih, List.length_append, List.length_singleton, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' := Finset.mem_range.mp hk
      unfold mu
      rw [g1 k hk', List.take_append_of_le_length hk'.le]
    · unfold mu
      rw [g2, List.take_left]

/-- The load vector of the online run on the instance of `l`. -/
noncomputable def onl (A : OnlineAlgorithm (Mt d)) (l : List (Rq d)) : Fin (Mt d) → ℝ :=
  lv d l (mu d A l)

lemma onl_eq (A : OnlineAlgorithm (Mt d)) (l : List (Rq d)) :
    loadVec (SymNormLoad.Supplement.relatedTimes (vv d) (fun j : Fin (Jb d l).length => (Jb d l)[j.val]))
      (runAssign A (SymNormLoad.Supplement.relatedTimes (vv d)
        (fun j : Fin (Jb d l).length => (Jb d l)[j.val]))) = onl d A l := by
  funext i
  rw [load_run, sched_Jb]
  rfl

/-- Per-run bound for the online algorithm: the game allocation costs at most `17/16 Ψ(L)`. -/
lemma sim (A : OnlineAlgorithm (Mt d)) :
    ∃ alg : List (Rq d) → Co d → ℝ, Valid alg ∧
      ∀ l : List (Rq d), Supp d l → F d (fin alg l) ≤ 17/16 * Psi d (onl d A l) := by
  classical
  let m : List (Rq d) → ℕ → ℕ → Fin (Mt d) := fun p => mu d A p
  let c : List (Rq d) → Co d → ℝ := fun p w =>
    if ty w = p.getD (p.length - 1) 0 then
      (cnt d p (m p) (p.length - 1) ((en d).symm w) : ℝ) / nj d (p.getD (p.length - 1) 0)
    else 0
  let δ : List (Rq d) → ℝ := fun p =>
    (out d p (m p) (p.length - 1) : ℝ) / nj d (p.getD (p.length - 1) 0)
  let ex : List (Rq d) → Co d → ℝ := fun p w =>
    if w = rep d (p.getD (p.length - 1) 0) then δ p else 0
  let alg : List (Rq d) → Co d → ℝ := fun p w => c p w + ex p w
  have c0 : ∀ p w, 0 ≤ c p w := by
    intro p w
    simp only [c]
    split
    · positivity
    · exact le_rfl
  have δ0 : ∀ p, 0 ≤ δ p := fun p => by simp only [δ]; positivity
  have ex0 : ∀ p w, 0 ≤ ex p w := by
    intro p w
    simp only [ex]
    split
    · exact δ0 p
    · exact le_rfl
  have csum : ∀ p, ∑ w, c p w + δ p = 1 := by
    intro p
    set k := p.length - 1
    set r := p.getD k 0 with hr
    have np : (0:ℝ) < nj d r := by exact_mod_cast nj_pos d r
    have e1 : ∑ w, c p w = (∑ g ∈ Q d r, (cnt d p (m p) k g : ℝ)) / nj d r := by
      rw [← (en d).sum_comp, Finset.sum_div, Q, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      simp only [c, Equiv.symm_apply_apply]
      rfl
    have e2 : (∑ g ∈ Q d r, cnt d p (m p) k g) + out d p (m p) k = nj d r := by
      have f := Finset.card_filter_add_card_filter_not (s := Finset.range (nj d r))
        (fun j => grp d (m p k j) ∈ Q d r)
      rw [Finset.card_range] at f
      have g : ((Finset.range (nj d r)).filter (fun j => grp d (m p k j) ∈ Q d r)).card
          = ∑ g ∈ Q d r, cnt d p (m p) k g := by
        rw [Finset.card_eq_sum_card_fiberwise
          (s := (Finset.range (nj d r)).filter (fun j => grp d (m p k j) ∈ Q d r))
          (f := fun j => grp d (m p k j)) (t := Q d r)
          (fun j hj => (Finset.mem_filter.mp hj).2)]
        refine Finset.sum_congr rfl (fun g hg => ?_)
        unfold cnt
        rw [← hr, Finset.filter_filter]
        congr 1
        refine Finset.filter_congr (fun j _ => ?_)
        constructor
        · intro h; exact h.2
        · intro h; exact ⟨h ▸ hg, h⟩
      rw [g] at f
      exact f
    rw [e1]
    simp only [δ]
    change (∑ g ∈ Q d r, (cnt d p (m p) k g : ℝ)) / nj d r + (out d p (m p) k : ℝ) / nj d r = 1
    rw [← add_div, div_eq_one_iff_eq np.ne']
    exact_mod_cast e2
  have hv : Valid alg := by
    intro l r
    have last : (l ++ [r]).getD ((l ++ [r]).length - 1) 0 = r := by
      rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
        List.getD_append_right _ _ _ _ le_rfl]
      simp
    refine ⟨fun w => add_nonneg (c0 _ _) (ex0 _ _), fun w hw => ?_, ?_⟩
    · simp only [alg, c, ex, last]
      rw [if_neg hw, if_neg, add_zero]
      intro e
      exact hw (by rw [e, ty_rep])
    · have := csum (l ++ [r])
      simp only [alg, Finset.sum_add_distrib]
      have e : ∑ w, ex (l ++ [r]) w = δ (l ++ [r]) := by
        simp only [ex]
        rw [Finset.sum_ite_eq' Finset.univ]
        simp
      rw [e]; exact this
  refine ⟨alg, hv, fun l hl => ?_⟩
  have props := Supp_props d l hl
  set L := onl d A l with hL
  set C := Psi d L with hC
  have C0 : 0 ≤ C := F_nonneg _ _
  -- prefix quantities agree with those of the full sequence
  have pre : ∀ k < l.length, (l.take (k+1)).length - 1 = k
      ∧ (l.take (k+1)).getD k 0 = l.getD k 0
      ∧ ∀ j, m (l.take (k+1)) k j = m l k j := by
    intro k hk
    have a : (l.take (k+1)).length - 1 = k := by rw [List.length_take]; omega
    have b : (l.take (k+1)).getD k 0 = l.getD k 0 := by
      simp [List.getD_eq_getElem?_getD]
    refine ⟨a, b, fun j => ?_⟩
    simp only [m, mu]
    rw [b, List.take_take, min_eq_left (Nat.le_succ k)]
  have cnt_pre : ∀ k < l.length, ∀ g, cnt d (l.take (k+1)) (m (l.take (k+1))) k g
      = cnt d l (m l) k g := by
    intro k hk g
    unfold cnt
    simp only [(pre k hk).2.1, (pre k hk).2.2]
  have out_pre : ∀ k < l.length, out d (l.take (k+1)) (m (l.take (k+1))) k
      = out d l (m l) k := by
    intro k hk
    unfold out
    simp only [(pre k hk).2.1, (pre k hk).2.2]
  let x : Co d → ℝ := fun w => ∑ k ∈ Finset.range l.length, c (l.take (k+1)) w
  let y : Co d → ℝ := fun w => ∑ k ∈ Finset.range l.length, ex (l.take (k+1)) w
  have dec : fin alg l = x + y := by
    funext w
    simp only [fin, alg, x, y, Pi.add_apply, Finset.sum_add_distrib]
  have hx : F d x ≤ C := by
    refine F_mono d _ _ (fun w => Finset.sum_nonneg (fun k _ => c0 _ _)) (fun w => ?_)
    set g := (en d).symm w with hg
    have cv : ∀ k < l.length, c (l.take (k+1)) w
        = if ty w = l.getD k 0 then (cnt d l (m l) k g : ℝ) / nj d (l.getD k 0) else 0 := by
      intro k hk
      simp only [c, (pre k hk).1, (pre k hk).2.1, cnt_pre k hk, ← hg]
    by_cases h : ∃ k < l.length, ty w = l.getD k 0
    · obtain ⟨k, hk, hw⟩ := h
      have only : x w = c (l.take (k+1)) w := by
        refine Finset.sum_eq_single k (fun k' hk' hne => ?_) (fun h => ?_)
        · have hk'' := Finset.mem_range.mp hk'
          rw [cv k' hk'', if_neg]
          intro e
          rw [hw, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk''] at e
          exact hne ((props.2.getElem_inj_iff).mp e).symm
        · exact absurd (Finset.mem_range.mpr hk) h
      rw [only, cv k hk, if_pos hw]
      have gb := group_bound d l (m l) g k hk
      change (cnt d l (m l) k g : ℝ) * pj d (l.getD k 0)
        ≤ C * (Bn d : ℝ)^((tau d g : ℤ) + 1) at gb
      have tg : tau d g = (kap d (l.getD k 0)).val := by
        unfold tau
        rw [hg, Equiv.apply_symm_apply, hw]
      rw [tg, ← vol] at gb
      have np : (0:ℝ) < nj d (l.getD k 0) := by exact_mod_cast nj_pos d _
      have le1 : (cnt d l (m l) k g : ℝ) / nj d (l.getD k 0) ≤ C := by
        rw [div_le_iff₀ np]
        refine le_of_mul_le_mul_right ?_ (pj_pos d (l.getD k 0))
        rw [mul_assoc]; exact gb
      -- sharper: compare with the scaled top sum
      have le2 : (cnt d l (m l) k g : ℝ) / nj d (l.getD k 0) ≤ Tg d L w := by
        unfold Tg
        rw [← hg, div_le_div_iff₀ np (zpow_pos (BR_pos d) _)]
        have h1 : ∑ i ∈ Gm d g, L i ≤ topk (mg d g) L := by
          have := le_topk (k := mg d g) L (Gm d g) (card_Gm d g).le
          refine le_trans (le_of_eq ?_) this
          exact Finset.sum_congr rfl (fun i _ => (abs_of_nonneg (lv_nonneg d _ _ _)).symm)
        have h2 : (cnt d l (m l) k g : ℝ) * pj d (l.getD k 0) ≤ (∑ i ∈ Gm d g, L i) * sp d g := by
          have e : ∀ i ∈ Gm d g, L i * sp d g = ∑ k' ∈ Finset.range l.length,
              ∑ j ∈ Finset.range (nj d (l.getD k' 0)),
                if m l k' j = i then pj d (l.getD k' 0) else 0 := by
            intro i hi
            have : vv d i = sp d g := by
              unfold vv
              rw [(Finset.mem_filter.mp hi).2]
            rw [hL]; unfold onl lv
            rw [this, div_mul_cancel₀ _ (sp_pos d g).ne']
          rw [Finset.sum_mul, Finset.sum_congr rfl e, Finset.sum_comm]
          refine le_trans (le_of_eq ?_)
            (Finset.single_le_sum (fun k' _ => ?_) (Finset.mem_range.mpr hk))
          · rw [Finset.sum_comm]
            unfold cnt
            rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_ite_eq]
            simp [Gm]
          · refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
            split
            · exact (pj_pos d _).le
            · exact le_rfl
        have h3 := h2.trans (mul_le_mul_of_nonneg_right h1 (sp_pos d g).le)
        have e : sp d g * (Bn d : ℝ)^(2 * ((g.val : ℤ) + 1))
            = (nj d (l.getD k 0) : ℝ) * pj d (l.getD k 0) := by
          rw [vol]; unfold sp
          rw [← zpow_add₀ (BR_pos d).ne', tg]
          congr 1; ring
        refine le_of_mul_le_mul_right ?_ (pj_pos d (l.getD k 0))
        calc (cnt d l (m l) k g : ℝ) * (Bn d : ℝ)^(2 * ((g.val : ℤ) + 1)) * pj d (l.getD k 0)
            = ((cnt d l (m l) k g : ℝ) * pj d (l.getD k 0))
                * (Bn d : ℝ)^(2 * ((g.val : ℤ) + 1)) := by ring
          _ ≤ (topk (mg d g) L * sp d g) * (Bn d : ℝ)^(2 * ((g.val : ℤ) + 1)) :=
              mul_le_mul_of_nonneg_right h3 (zpow_nonneg (BR_pos d).le _)
          _ = topk (mg d g) L * (nj d (l.getD k 0) : ℝ) * pj d (l.getD k 0) := by
              rw [mul_assoc, e]; ring
      exact le2
    · have : x w = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hk' := Finset.mem_range.mp hk
        rw [cv k hk', if_neg]
        exact fun e => h ⟨k, hk', e⟩
      rw [this]; exact Tg_nonneg d _ _
  -- F x ≤ F (Tg L) = C
  have hy : F d y ≤ C / 16 := by
    refine (F_le_sum d y).trans ?_
    have y0 : ∀ w, 0 ≤ y w := fun w => Finset.sum_nonneg (fun k _ => ex0 _ _)
    have e : ∑ w, |y w| = ∑ k ∈ Finset.range l.length, δ (l.take (k+1)) := by
      rw [Finset.sum_congr rfl (fun w _ => abs_of_nonneg (y0 w))]
      simp only [y]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [ex]
      rw [Finset.sum_ite_eq' Finset.univ]
      simp
    rw [e]
    have Rp : (0:ℝ) < R d := by unfold R; positivity
    have each : ∀ k ∈ Finset.range l.length, δ (l.take (k+1)) ≤ C / (16 * R d) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [δ, (pre k hk').1, (pre k hk').2.1, out_pre k hk']
      exact out_bound d l (m l) k hk'
    refine (Finset.sum_le_card_nsmul _ _ _ each).trans ?_
    rw [Finset.card_range, nsmul_eq_mul, props.1]
    have le : ((2^d : ℕ) : ℝ) ≤ (R d : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) d
    refine (mul_le_mul_of_nonneg_right le (by positivity)).trans (le_of_eq ?_)
    field_simp
  rw [dec]
  have := F_add d x y
  linarith

/-! ### Offline schedule (Lemma 4.6) -/

lemma count_mod (m q a : ℕ) (ha : a < m) :
    ∑ j ∈ Finset.range (m * q), (if j % m = a then (1:ℕ) else 0) = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have : ∑ x ∈ Finset.range m, (if (m * q + x) % m = a then (1:ℕ) else 0) = 1 := by
      have e : ∀ x ∈ Finset.range m, (if (m * q + x) % m = a then (1:ℕ) else 0)
          = if x = a then 1 else 0 := by
        intro x hx
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
      rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' (Finset.range m),
        if_pos (Finset.mem_range.mpr ha)]
    rw [this]

lemma off (l : List (Rq d)) (hl : Supp d l) :
    ∃ σ : Fin (Jb d l).length → Fin (Mt d),
      Psi d (loadVec (SymNormLoad.Supplement.relatedTimes (vv d)
        (fun j : Fin (Jb d l).length => (Jb d l)[j.val])) σ) ≤ 2 := by
  classical
  have props := Supp_props d l hl
  obtain ⟨pick, hpick, hF⟩ := offline d l hl
  let gp : Rq d → Fin (R d) := fun r => (en d).symm (pick r)
  have gpQ : ∀ r, gp r ∈ Q d r := by
    intro r
    simp [Q, gp, hpick]
  let mach : Rq d → ℕ → Fin (Mt d) := fun r j =>
    (mq d).symm ⟨gp r, ⟨j % mg d (gp r), Nat.mod_lt _ (mg_pos d _)⟩⟩
  let P : List (Fin (Mt d) × ℝ) := l.flatMap (fun r =>
    (List.range (nj d r)).map (fun j => (mach r j, pj d r)))
  have Psnd : P.map Prod.snd = Jb d l := by
    simp only [P, Jb, List.map_flatMap, List.map_map]
    refine List.flatMap_congr (fun r _ => ?_)
    have e : (Prod.snd ∘ fun j => (mach r j, pj d r)) = fun _ => pj d r := rfl
    rw [e, List.map_const', List.length_range]
  have Plen : P.length = (Jb d l).length := by rw [← Psnd, List.length_map]
  let σ : Fin (Jb d l).length → Fin (Mt d) := fun j => (P[j.val]'(by rw [Plen]; exact j.isLt)).1
  refine ⟨σ, ?_⟩
  set L := loadVec (SymNormLoad.Supplement.relatedTimes (vv d)
        (fun j : Fin (Jb d l).length => (Jb d l)[j.val])) σ with hL
  -- the load of each machine
  let ys : Fin (R d) → ℝ := fun g => if ∃ r ∈ l, gp r = g then 1 else 0
  have load : ∀ i, L i = ys (grp d i) * (Bn d : ℝ)^(-(2 * (((grp d i).val : ℤ) + 1))) := by
    intro i
    have s1 : L i = (P.map (fun x => if x.1 = i then x.2 else 0)).sum / vv d i := by
      rw [hL]
      unfold loadVec
      have e : (P.map (fun x => if x.1 = i then x.2 else 0)).sum
          = ∑ j : Fin (Jb d l).length, if σ j = i then (Jb d l)[j.val] else 0 := by
        rw [← Fin.sum_univ_fun_getElem P (fun x => if x.1 = i then x.2 else 0),
          ← (finCongr Plen).symm.sum_comp]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have h2 : (P[j.val]'(by rw [Plen]; exact j.isLt)).2 = (Jb d l)[j.val] := by
          have := List.getElem_of_eq Psnd (i := j.val)
            (by rw [List.length_map, Plen]; exact j.isLt)
          rwa [List.getElem_map] at this
        rw [← h2]
        rfl
      rw [e, Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split
      · simp [SymNormLoad.Supplement.relatedTimes]
      · simp
    have s2 : (P.map (fun x => if x.1 = i then x.2 else 0)).sum
        = ∑ r ∈ l.toFinset, if gp r = grp d i then
            ((nj d r / mg d (gp r) : ℕ) : ℝ) * pj d r else 0 := by
      rw [List.sum_toFinset _ props.2]
      simp only [P, List.map_flatMap, List.map_map]
      rw [List.flatMap_def, List.sum_flatten, List.map_map]
      congr 1
      refine List.map_congr_left (fun r _ => ?_)
      have e : ((List.range (nj d r)).map ((fun x : Fin (Mt d) × ℝ => if x.1 = i then x.2 else 0)
            ∘ fun j => (mach r j, pj d r))).sum
          = ∑ j ∈ Finset.range (nj d r), if mach r j = i then pj d r else 0 := by
        rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
        rfl
      rw [Function.comp, e]
      split
      · next h =>
        have key : ∀ j, mach r j = i ↔ j % mg d (gp r) = (mq d i).2.val := by
          intro j
          simp only [mach]
          rw [Equiv.symm_apply_eq]
          have : ∀ (g g' : Fin (R d)) (a : Fin (mg d g)) (b : Fin (mg d g')), g = g' →
              ((⟨g, a⟩ : Σ g, Fin (mg d g)) = ⟨g', b⟩ ↔ a.val = b.val) := by
            intro g g' a b e
            subst e
            simp [Fin.ext_iff]
          exact this _ _ _ _ h
        have dvd : mg d (gp r) ∣ nj d r := by
          have le : gp r ≤ top_g d r := Finset.le_max' _ _ (gpQ r)
          have le' : (gp r).val ≤ (top_g d r).val := le
          exact pow_dvd_pow _ (by omega)
        have cm := count_mod (mg d (gp r)) (nj d r / mg d (gp r)) (mq d i).2.val
          (by
            have := (mq d i).2.isLt
            have e : mg d (gp r) = mg d (mq d i).1 := by rw [h]; rfl
            rw [e]; exact this)
        rw [Nat.mul_div_cancel' dvd] at cm
        have cm' : (∑ j ∈ Finset.range (nj d r),
            (if j % mg d (gp r) = (mq d i).2.val then (1:ℝ) else 0))
            = ((nj d r / mg d (gp r) : ℕ) : ℝ) := by
          have := congrArg (fun n : ℕ => (n : ℝ)) cm
          simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using this
        rw [← cm', Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [key, ite_mul, one_mul, zero_mul]
      · next h =>
        refine Finset.sum_eq_zero (fun j _ => if_neg (fun e => h ?_))
        rw [← e]
        simp [grp, mach]
    have s3 : ∀ r, gp r = grp d i → ((nj d r / mg d (gp r) : ℕ) : ℝ) * pj d r
        = (Bn d : ℝ)^(-(2 * (((grp d i).val : ℤ) + 1))) * vv d i := by
      intro r h
      have le : gp r ≤ top_g d r := Finset.le_max' _ _ (gpQ r)
      have le' : (gp r).val ≤ (top_g d r).val := le
      have dvd : mg d (gp r) ∣ nj d r := pow_dvd_pow _ (by omega)
      have mne : (mg d (gp r) : ℝ) ≠ 0 := by exact_mod_cast (mg_pos d _).ne'
      rw [Nat.cast_div dvd mne, div_mul_eq_mul_div, vol, div_eq_iff mne, mg_cast]
      unfold vv sp
      rw [← h]
      have tk : tau d (gp r) = (kap d r).val := (tau_of_mem d r _).mp (gpQ r)
      rw [tk, ← zpow_add₀ (BR_pos d).ne', ← zpow_add₀ (BR_pos d).ne']
      congr 1; ring
    rw [s1, s2, div_eq_iff (vv_pos d i).ne']
    by_cases h : ∃ r ∈ l, gp r = grp d i
    · obtain ⟨r, hr, e⟩ := h
      rw [Finset.sum_eq_single r]
      · rw [if_pos e, s3 r e]
        simp only [ys]
        rw [if_pos ⟨r, hr, e⟩, one_mul]
      · intro r' _ hne
        rw [if_neg]
        intro e'
        have a : ty (pick r') = ty (pick r) := by
          have := (en d).symm.injective (e'.trans e.symm)
          rw [this]
        rw [hpick, hpick] at a
        exact hne a
      · intro hn
        exact absurd (List.mem_toFinset.mpr hr) hn
    · rw [Finset.sum_eq_zero]
      · simp only [ys]
        rw [if_neg h, zero_mul, zero_mul]
      · intro r hr
        rw [if_neg]
        exact fun e => h ⟨r, List.mem_toFinset.mp hr, e⟩
  -- bounding the top sums
  have ys0 : ∀ g, 0 ≤ ys g := fun g => by simp only [ys]; split <;> norm_num
  have ys1 : ∀ g, ys g ≤ 1 := fun g => by simp only [ys]; split <;> norm_num
  have B0 := BR_pos d
  have Tb : ∀ w, Tg d L w ≤ ys ((en d).symm w) + (R d : ℝ) / (Bn d : ℝ)^2 := by
    intro w
    set g := (en d).symm w with hg
    have h1 : topk (mg d g) L ≤ ∑ h : Fin (R d),
        ((min (mg d h) (mg d g) : ℕ) : ℝ) * (ys h * (Bn d : ℝ)^(-(2 * ((h.val : ℤ) + 1)))) := by
      refine topk_le _ _ (fun S hS => ?_)
      have e : ∑ i ∈ S, |L i| = ∑ h : Fin (R d), ∑ i ∈ S.filter (fun i => grp d i = h), |L i| :=
        (Finset.sum_fiberwise S (grp d) _).symm
      rw [e]
      refine Finset.sum_le_sum (fun h _ => ?_)
      have v0 : 0 ≤ ys h * (Bn d : ℝ)^(-(2 * ((h.val : ℤ) + 1))) :=
        mul_nonneg (ys0 h) (zpow_nonneg B0.le _)
      have c : ∀ i ∈ S.filter (fun i => grp d i = h),
          |L i| = ys h * (Bn d : ℝ)^(-(2 * ((h.val : ℤ) + 1))) := by
        intro i hi
        rw [load, (Finset.mem_filter.mp hi).2, abs_of_nonneg v0]
      rw [Finset.sum_congr rfl c, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ v0
      have : (S.filter (fun i => grp d i = h)).card ≤ min (mg d h) (mg d g) := by
        refine le_min ?_ ((Finset.card_filter_le _ _).trans hS)
        rw [← card_Gm d h]
        refine Finset.card_le_card (fun i hi => ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      exact_mod_cast this
    unfold Tg
    rw [← hg, div_le_iff₀ (zpow_pos B0 _)]
    refine h1.trans ?_
    have term : ∀ h : Fin (R d),
        ((min (mg d h) (mg d g) : ℕ) : ℝ) * (ys h * (Bn d : ℝ)^(-(2 * ((h.val : ℤ) + 1))))
          ≤ ((if h = g then ys g else 0) + 1 / (Bn d : ℝ)^2)
              * (Bn d : ℝ)^(2 * ((g.val : ℤ) + 1)) := by
      intro h
      have X : (0:ℝ) < (Bn d : ℝ)^(2 * ((g.val : ℤ) + 1)) := zpow_pos B0 _
      have Y : (0:ℝ) ≤ 1 / (Bn d : ℝ)^2 := by positivity
      by_cases e : h = g
      · subst e
        rw [if_pos rfl, min_self, mg_cast]
        have : (Bn d : ℝ)^(4 * ((g.val : ℤ) + 1)) * (Bn d : ℝ)^(-(2 * ((g.val : ℤ) + 1)))
            = (Bn d : ℝ)^(2 * ((g.val : ℤ) + 1)) := by
          rw [← zpow_add₀ B0.ne']; congr 1; ring
        rw [mul_left_comm, this]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right Y) X.le
      · rw [if_neg e, zero_add]
        have key : ∃ z : ℤ, z ≤ 2 * ((g.val : ℤ) + 1) - 2 ∧
            ((min (mg d h) (mg d g) : ℕ) : ℝ) * (Bn d : ℝ)^(-(2 * ((h.val : ℤ) + 1)))
              ≤ (Bn d : ℝ)^z := by
          have ne : h.val ≠ g.val := fun c => e (Fin.ext c)
          rcases lt_or_gt_of_ne ne with c | c
          · refine ⟨2 * ((h.val : ℤ) + 1), by omega, ?_⟩
            have a : ((min (mg d h) (mg d g) : ℕ) : ℝ) ≤ (mg d h : ℝ) := by
              exact_mod_cast min_le_left _ _
            refine (mul_le_mul_of_nonneg_right a (zpow_nonneg B0.le _)).trans (le_of_eq ?_)
            rw [mg_cast, ← zpow_add₀ B0.ne']; congr 1; ring
          · refine ⟨4 * ((g.val : ℤ) + 1) - 2 * ((h.val : ℤ) + 1), by omega, ?_⟩
            have a : ((min (mg d h) (mg d g) : ℕ) : ℝ) ≤ (mg d g : ℝ) := by
              exact_mod_cast min_le_right _ _
            refine (mul_le_mul_of_nonneg_right a (zpow_nonneg B0.le _)).trans (le_of_eq ?_)
            rw [mg_cast, ← zpow_add₀ B0.ne']; congr 1
        obtain ⟨z, hz, hb⟩ := key
        have r : 1 / (Bn d : ℝ)^2 * (Bn d : ℝ)^(2 * ((g.val : ℤ) + 1))
            = (Bn d : ℝ)^(2 * ((g.val : ℤ) + 1) - 2) := by
          rw [zpow_sub₀ B0.ne', one_div_mul_eq_div]
          norm_cast
        rw [r]
        calc ((min (mg d h) (mg d g) : ℕ) : ℝ) * (ys h * (Bn d : ℝ)^(-(2 * ((h.val : ℤ) + 1))))
            = ys h * (((min (mg d h) (mg d g) : ℕ) : ℝ)
                * (Bn d : ℝ)^(-(2 * ((h.val : ℤ) + 1)))) := by ring
          _ ≤ 1 * (Bn d : ℝ)^z :=
              mul_le_mul (ys1 h) hb (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg B0.le _))
                zero_le_one
          _ ≤ _ := by
              rw [one_mul]
              exact zpow_le_zpow_right₀ (BR_one d) hz
    refine (Finset.sum_le_sum (fun h _ => term h)).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ,
      if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div]
  -- conclude
  set q : ℝ := (R d : ℝ) / (Bn d : ℝ)^2 with hq
  have q0 : 0 ≤ q := by positivity
  let u : Co d → ℝ := fun w => ys ((en d).symm w)
  have u_eq : u = ind (l.map pick) := by
    funext w
    simp only [u, ys, ind]
    refine if_congr ?_ rfl rfl
    rw [List.mem_map]
    constructor
    · rintro ⟨r, hr, e⟩
      exact ⟨r, hr, (en d).symm.injective e⟩
    · rintro ⟨r, hr, e⟩
      exact ⟨r, hr, by simp only [gp, e]⟩
  unfold Psi
  refine (F_mono d _ (u + fun _ => q) (Tg_nonneg d _) (fun w => Tb w)).trans ?_
  refine (F_add d _ _).trans ?_
  have a : F d u ≤ 1 := by rw [u_eq]; exact hF
  have b : F d (fun _ : Co d => q) ≤ 1 := by
    refine (F_le_sum d _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, abs_of_nonneg q0]
    have c : Fintype.card (Co d) = R d := by simp [R]
    rw [c, hq, mul_div_assoc', div_le_one (by positivity)]
    have R1 : (1:ℝ) ≤ R d := by
      unfold R; push_cast; exact one_le_pow₀ (by norm_num)
    have e : (Bn d : ℝ) = 64 * (R d : ℝ)^2 := by unfold Bn; push_cast; ring
    rw [e]
    have : (R d : ℝ) ≤ 64 * (R d : ℝ)^2 := by nlinarith
    have h0 : (0:ℝ) ≤ R d := by positivity
    nlinarith
  linarith

/-! ### The competitive-ratio bound at depth `d` -/

lemma ratio (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → OnlineAlgorithm (Mt d))
    (hmeas : ∀ (N : ℕ) (s : Fin N → ℝ), (∀ j, 0 < s j) →
      Measurable (fun ω => runAssign (A ω) (SymNormLoad.Supplement.relatedTimes (vv d) s)))
    (ρ : ℝ) (hρ : SymNormLoad.Supplement.IsRandCompetitiveRelated (Psi d) (vv d) μ A ρ) :
    8/17 * (3/2 : ℝ)^d ≤ ρ := by
  let s : (l : List (Rq d)) → Fin (Jb d l).length → ℝ := fun l j => (Jb d l)[j.val]
  have spos : ∀ l j, 0 < s l j := fun l j => Jb_pos d l _ (List.getElem_mem _)
  let h : List (Rq d) → Ω → ℝ := fun l ω => Psi d (onl d (A ω) l)
  have hi : ∀ l, Integrable (h l) μ := by
    intro l
    let f : (Fin (Jb d l).length → Fin (Mt d)) → ℝ := fun σ =>
      Psi d (loadVec (SymNormLoad.Supplement.relatedTimes (vv d) (s l)) σ)
    have e : h l = fun ω => f (runAssign (A ω)
        (SymNormLoad.Supplement.relatedTimes (vv d) (s l))) := by
      funext ω
      simp only [h, f, s, onl_eq]
    rw [e]
    have m := hmeas _ (s l) (spos l)
    refine Integrable.of_bound
      ((measurable_of_countable f).comp m).aestronglyMeasurable (∑ σ, |f σ|)
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun σ => |f σ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  -- expected cost is at most 2ρ on every sequence, and positive
  have P0 : ∀ x, 0 ≤ Psi d x := fun x => F_nonneg _ _
  have h0 : ∀ l, 0 ≤ ∫ ω, h l ω ∂μ := fun l => integral_nonneg (fun ω => P0 _)
  have up : ∀ l, Supp d l → ∃ c : ℝ, 0 ≤ c ∧ c ≤ 2 ∧ ∫ ω, h l ω ∂μ ≤ ρ * c := by
    intro l hl
    obtain ⟨σ, hσ⟩ := off d l hl
    refine ⟨_, P0 _, hσ, ?_⟩
    have := hρ _ (s l) (spos l) σ
    refine le_trans (le_of_eq ?_) this
    refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
    simp only [h, s, onl_eq]
  have low : (3/2 : ℝ)^d ≤ 17/16 * Av d (fun l => ∫ ω, h l ω ∂μ) := by
    have I := Av_integral μ d h hi
    have pt : ∀ ω, (3/2 : ℝ)^d ≤ 17/16 * Av d (fun l => h l ω) := by
      intro ω
      obtain ⟨alg, hv, hb⟩ := sim d (A ω)
      rw [← Av_mul]
      exact (online d alg hv).trans (Av_le d _ _ hb)
    have := integral_mono (μ := μ) (integrable_const ((3/2 : ℝ)^d)) (I.1.const_mul (17/16)) pt
    rw [integral_const_mul, I.2] at this
    simpa using this
  have pos : (0:ℝ) < (3/2 : ℝ)^d := by positivity
  have ρ0 : 0 ≤ ρ := by
    by_contra c
    have c' : ρ < 0 := not_le.mp c
    have : Av d (fun l => ∫ ω, h l ω ∂μ) ≤ Av d (fun _ => 0) := by
      refine Av_le d _ _ (fun l hl => ?_)
      obtain ⟨x, x0, _, hx⟩ := up l hl
      exact hx.trans (mul_nonpos_of_nonpos_of_nonneg c'.le x0)
    rw [Av_const] at this
    linarith
  have : Av d (fun l => ∫ ω, h l ω ∂μ) ≤ Av d (fun _ => ρ * 2) := by
    refine Av_le d _ _ (fun l hl => ?_)
    obtain ⟨x, _, x2, hx⟩ := up l hl
    exact hx.trans (mul_le_mul_of_nonneg_left x2 ρ0)
  rw [Av_const] at this
  linarith

end Inst

end SymNormLoad.Dev.T41

namespace SymNormLoad.Supplement

open SymNormLoad.Dev.T41

theorem chk_theorem_4_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ N₀ : ℕ, ∃ M : ℕ, N₀ ≤ M ∧ 16 ≤ M ∧
      ∃ v : Fin M → ℝ, (∀ i, 0 < v i) ∧
      ∃ Ψ : (Fin M → ℝ) → ℝ, IsMonotoneSymmetricNorm Ψ ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → OnlineAlgorithm M),
        (∀ (N : ℕ) (s : Fin N → ℝ), (∀ j, 0 < s j) →
          Measurable (fun ω => runAssign (A ω) (relatedTimes v s))) →
        ∀ ρ : ℝ, IsRandCompetitiveRelated Ψ v μ A ρ →
          c * (Real.log M / Real.log (Real.log M)) ^ Real.logb 4 (3 / 2) ≤ ρ := by
  set α : ℝ := Real.logb 4 (3/2) with hα
  have α0 : 0 ≤ α := Real.logb_nonneg (by norm_num) (by norm_num)
  have h21 : (0:ℝ) < (21:ℝ)^α := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨8/17 / (21:ℝ)^α, div_pos (by norm_num) h21, fun N₀ => ?_⟩
  set d := N₀ + 1 with hd
  have R4 : 4 ≤ R d := by
    have : 4^1 ≤ 4^d := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa [R] using this
  have NR : N₀ ≤ R d := by
    have : d < 4^d := Nat.lt_pow_self (by norm_num)
    unfold R; omega
  have Bge : R d ≤ Bn d := by
    unfold Bn
    nlinarith
  have B16 : 16 ≤ Bn d := by
    unfold Bn
    nlinarith
  have B1 : 1 ≤ Bn d := by omega
  have g0 : (0 : ℕ) < R d := by omega
  have MB : Bn d ≤ Mt d := by
    have h1 : mg d ⟨0, g0⟩ ≤ Mt d :=
      Finset.single_le_sum (f := mg d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    refine le_trans ?_ h1
    exact Nat.le_self_pow (by simp) _
  have Mlow : (Bn d)^(4 * R d) ≤ Mt d := by
    have h1 : mg d ⟨R d - 1, by omega⟩ ≤ Mt d :=
      Finset.single_le_sum (f := mg d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    refine le_trans (le_of_eq ?_) h1
    unfold mg
    congr 1
    simp only
    omega
  have Mup : Mt d ≤ R d * (Bn d)^(4 * R d) := by
    have : ∀ g ∈ (Finset.univ : Finset (Fin (R d))), mg d g ≤ (Bn d)^(4 * R d) := by
      intro g _
      have := g.isLt
      exact Nat.pow_le_pow_right B1 (by omega)
    have h := Finset.sum_le_card_nsmul _ _ _ this
    rwa [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  refine ⟨Mt d, by omega, by omega, vv d, vv_pos d, Psi d, Psi_norm d, ?_⟩
  intro Ω _ μ _ A hmeas ρ hρ
  have main := ratio d Ω μ A hmeas ρ hρ
  refine le_trans ?_ main
  set Rr : ℝ := (R d : ℝ) with hRr
  have Rr4 : (4:ℝ) ≤ Rr := by rw [hRr]; exact_mod_cast R4
  have Br : (Bn d : ℝ) = 64 * Rr^2 := by rw [hRr]; unfold Bn; push_cast; ring
  have Bpos : (0:ℝ) < (Bn d : ℝ) := BR_pos d
  have Mpos : (0:ℝ) < (Mt d : ℝ) := by exact_mod_cast Mt_pos d
  have lR1 : 1 ≤ Real.log Rr := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have lB1 : 1 ≤ Real.log (Bn d : ℝ) := by
    rw [Real.le_log_iff_exp_le Bpos]
    have := Real.exp_one_lt_d9
    have : (16:ℝ) ≤ (Bn d : ℝ) := by exact_mod_cast B16
    linarith
  have lB : Real.log (Bn d : ℝ) ≤ 5 * Real.log Rr := by
    rw [Br, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have e : Real.log 64 = 3 * Real.log 4 := by
      rw [show (64:ℝ) = 4^3 by norm_num, Real.log_pow]
      norm_num
    have l4 : Real.log 4 ≤ Real.log Rr := Real.log_le_log (by norm_num) Rr4
    rw [e]
    push_cast
    linarith
  have lMlow : 4 * Rr * Real.log (Bn d : ℝ) ≤ Real.log (Mt d : ℝ) := by
    have h : ((Bn d : ℝ))^(4 * R d) ≤ (Mt d : ℝ) := by exact_mod_cast Mlow
    have := Real.log_le_log (pow_pos Bpos _) h
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at this
    exact this
  have lMup : Real.log (Mt d : ℝ) ≤ Real.log Rr + 4 * Rr * Real.log (Bn d : ℝ) := by
    have h : (Mt d : ℝ) ≤ Rr * ((Bn d : ℝ))^(4 * R d) := by rw [hRr]; exact_mod_cast Mup
    have := Real.log_le_log Mpos h
    rw [Real.log_mul (by positivity) (pow_pos Bpos _).ne', Real.log_pow, Nat.cast_mul,
      Nat.cast_ofNat] at this
    exact this
  have lMR : Rr ≤ Real.log (Mt d : ℝ) := by
    have : Rr * 1 ≤ 4 * Rr * Real.log (Bn d : ℝ) :=
      mul_le_mul (by linarith) lB1 zero_le_one (by linarith)
    linarith
  have llM : Real.log Rr ≤ Real.log (Real.log (Mt d : ℝ)) :=
    Real.log_le_log (by linarith) lMR
  have llMpos : 0 < Real.log (Real.log (Mt d : ℝ)) := by linarith
  have ratio_le : Real.log (Mt d : ℝ) / Real.log (Real.log (Mt d : ℝ)) ≤ 21 * Rr := by
    rw [div_le_iff₀ llMpos]
    have a : Rr * Real.log (Bn d : ℝ) ≤ Rr * (5 * Real.log Rr) :=
      mul_le_mul_of_nonneg_left lB (by linarith)
    have b : Real.log Rr ≤ Rr * Real.log Rr := le_mul_of_one_le_left (by linarith) (by linarith)
    have c : 21 * Rr * Real.log Rr ≤ 21 * Rr * Real.log (Real.log (Mt d : ℝ)) :=
      mul_le_mul_of_nonneg_left llM (by linarith)
    linarith
  have ratio0 : 0 ≤ Real.log (Mt d : ℝ) / Real.log (Real.log (Mt d : ℝ)) :=
    div_nonneg (by linarith) llMpos.le
  have pw := Real.rpow_le_rpow ratio0 ratio_le α0
  have e4 : Rr ^ α = (3/2 : ℝ)^d := by
    have : Rr = (4:ℝ)^d := by rw [hRr]; unfold R; push_cast; rfl
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), hα,
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]
  rw [Real.mul_rpow (by norm_num) (by linarith), e4] at pw
  calc 8/17 / (21:ℝ)^α * (Real.log (Mt d : ℝ) / Real.log (Real.log (Mt d : ℝ)))^α
      ≤ 8/17 / (21:ℝ)^α * ((21:ℝ)^α * (3/2)^d) :=
        mul_le_mul_of_nonneg_left pw (div_nonneg (by norm_num) h21.le)
    _ = 8/17 * (3/2 : ℝ)^d := by
        rw [← mul_assoc, div_mul_cancel₀ _ h21.ne']

end SymNormLoad.Supplement
end

theorem solution : type_of% @SymNormLoad.Supplement.chk_theorem_4_1 := @SymNormLoad.Supplement.chk_theorem_4_1
