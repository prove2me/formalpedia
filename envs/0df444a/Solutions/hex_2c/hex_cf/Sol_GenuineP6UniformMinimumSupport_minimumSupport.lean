-- Prove2me | solution 1 for GenuineP6UniformMinimumSupport.minimumSupport
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T17:37:09.901787+00:00
-- url     : https://prove2.me/submissions/2800f334-e28c-4b7f-8368-29c00b2c13be

import Definitions.hex_6c.hex_ec.Def_T69GenuineP6Support
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

open scoped BigOperators

namespace GenuineP6UniformMinimumSupport

/-- Restrict a nonnegative finite weighted sum to its positive support and a predicate. -/
private theorem sum_eq_positive_support {α : Type*} (s : Finset α) (w : α → ℝ)
    (p : α → Prop) [DecidablePred p] [DecidablePred (fun x => 0 < w x)]
    (hw : ∀ x ∈ s, 0 ≤ w x) :
    (∑ x ∈ s, if p x then w x else 0) =
      ∑ x ∈ s.filter (fun x => 0 < w x ∧ p x), w x := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hp : p x
  · by_cases hpos : 0 < w x
    · simp [hp, hpos]
    · have hz : w x = 0 := by have := hw x hx; linarith
      simp [hp, hpos, hz]
  · simp [hp]

private theorem isLaw_nonneg (μ : History → ℝ) (hμ : IsLaw μ) (q : History) :
    0 ≤ μ q := by
  classical
  rcases hμ with ⟨hpos, hoff, _⟩
  by_cases hg : Genuine q
  · exact hpos q hg
  · rw [hoff q hg]

/-- Each coordinate barycenter is exactly the mass of its positive-support fiber. -/
theorem barycenter_eq_positive_support_fiber (μ : History → ℝ) (hμ : IsLaw μ)
    (i : Fin 19) :
    barycenter μ i =
      ∑ q ∈ Finset.univ.filter
        (fun q : History => 0 < μ q ∧ q (coordinate i).1 = (coordinate i).2), μ q := by
  classical
  have hn := isLaw_nonneg μ hμ

  rw [barycenter]
  simp only [vertexVector, mul_ite, mul_one, mul_zero]
  exact sum_eq_positive_support Finset.univ μ
    (fun q : History => q (coordinate i).1 = (coordinate i).2)
    (fun q _ => hn q)
def stage5Edges : Finset Edge :=
  {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}

def stage6Edges : Finset Edge :=
  {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4),
    (2, 3), (2, 4), (3, 4)}

set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

private theorem genuine_stage5 (q : History) (h : Genuine q) : q 1 ∈ stage5Edges := by
  rcases h with ⟨h0, h1, _⟩
  simp [triangle] at h0
  rcases h0 with h0 | h0 | h0 <;>
    norm_num [afterStage4, insertVertex, triangle, undirectedEdge, h0, stage5Edges] at h1 ⊢ <;>
    tauto

private theorem genuine_stage6 (q : History) (h : Genuine q) : q 2 ∈ stage6Edges := by
  have h5 := genuine_stage5 q h
  rcases h with ⟨h0, _, h2⟩
  simp [triangle] at h0
  simp [stage5Edges] at h5
  rcases h0 with h0 | h0 | h0 <;>
    rcases h5 with h5 | h5 | h5 | h5 | h5 | h5 <;>
    norm_num [afterStage5, afterStage4, insertVertex, triangle, undirectedEdge,
      h0, h5, stage6Edges] at h2 ⊢ <;>
    tauto

theorem genuine_heads_in_stage_edges (q : History) (h : Genuine q) :
    q 1 ∈ stage5Edges ∧ q 2 ∈ stage6Edges :=
  ⟨genuine_stage5 q h, genuine_stage6 q h⟩

def stage5Index (j : Fin 6) : Fin 19 :=
  ⟨j.val + 3, by omega⟩

def stage6Index (j : Fin 10) : Fin 19 :=
  ⟨j.val + 9, by omega⟩

def stage5Edge (j : Fin 6) : Edge :=
  match j.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | _ => (2, 3)

def stage6Edge (j : Fin 10) : Edge :=
  match j.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | _ => (3, 4)

theorem coordinate_stage5Index (j : Fin 6) :
    coordinate (stage5Index j) = (1, stage5Edge j) := by
  fin_cases j <;> rfl

theorem coordinate_stage6Index (j : Fin 10) :
    coordinate (stage6Index j) = (2, stage6Edge j) := by
  fin_cases j <;> rfl

theorem uniformTarget_stage5Index (j : Fin 6) :
    uniformTarget (stage5Index j) = 1 / 6 := by
  fin_cases j <;> norm_num [uniformTarget, stage5Index]

theorem uniformTarget_stage6Index (j : Fin 10) :
    uniformTarget (stage6Index j) = 1 / 10 := by
  fin_cases j <;> norm_num [uniformTarget, stage6Index]


/-- Positive histories whose selected edge at a stage is the given edge. -/
noncomputable def positiveFiber (μ : History → ℝ) (stage : Fin 3) (e : Edge) :
    Finset History := by
  classical
  exact Finset.univ.filter fun q => 0 < μ q ∧ q stage = e

theorem stage5_fiber_mass (μ : History → ℝ) (hμ : IsLaw μ)
    (hmargin : HasUniformStageMarginals μ) (j : Fin 6) :
    (∑ q ∈ positiveFiber μ 1 (stage5Edge j), μ q) = 1 / 6 := by
  have h := hmargin (stage5Index j)
  rw [barycenter_eq_positive_support_fiber μ hμ, uniformTarget_stage5Index] at h
  simpa [positiveFiber, coordinate_stage5Index] using h

theorem stage6_fiber_mass (μ : History → ℝ) (hμ : IsLaw μ)
    (hmargin : HasUniformStageMarginals μ) (j : Fin 10) :
    (∑ q ∈ positiveFiber μ 2 (stage6Edge j), μ q) = 1 / 10 := by
  have h := hmargin (stage6Index j)
  rw [barycenter_eq_positive_support_fiber μ hμ, uniformTarget_stage6Index] at h
  simpa [positiveFiber, coordinate_stage6Index] using h

theorem stage6_fiber_nonempty (μ : History → ℝ) (hμ : IsLaw μ)
    (hmargin : HasUniformStageMarginals μ) (j : Fin 10) :
    (positiveFiber μ 2 (stage6Edge j)).Nonempty := by
  classical
  by_contra h
  have hempty : positiveFiber μ 2 (stage6Edge j) = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp h
  have hmass := stage6_fiber_mass μ hμ hmargin j
  rw [hempty, Finset.sum_empty] at hmass
  norm_num at hmass

theorem stage6_singleton_mass (μ : History → ℝ) (hμ : IsLaw μ)
    (hmargin : HasUniformStageMarginals μ) (j : Fin 10) (q : History)
    (h : positiveFiber μ 2 (stage6Edge j) = {q}) : μ q = 1 / 10 := by
  classical
  have hmass := stage6_fiber_mass μ hμ hmargin j
  rw [h] at hmass
  simpa using hmass

private theorem two_terms_le_sum {α : Type*} [DecidableEq α] (s : Finset α)
    (w : α → ℝ) (h : ∀ i ∈ s, 0 ≤ w i)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    w x + w y ≤ ∑ i ∈ s, w i := by
  have hsub : ({x, y} : Finset α) ⊆ s := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i hi _ => h i hi)
  simpa [hxy] using hle

theorem no_two_tenth_weights_same_stage5 (μ : History → ℝ) (hμ : IsLaw μ)
    (hmargin : HasUniformStageMarginals μ) (j : Fin 6) (q r : History)
    (hne : q ≠ r) (hq : μ q = 1 / 10) (hr : μ r = 1 / 10)
    (hqedge : q 1 = stage5Edge j) (hredge : r 1 = stage5Edge j) : False := by
  classical
  have hqmem : q ∈ positiveFiber μ 1 (stage5Edge j) := by
    simp [positiveFiber, hq, hqedge]
  have hrmem : r ∈ positiveFiber μ 1 (stage5Edge j) := by
    simp [positiveFiber, hr, hredge]
  have hsum := two_terms_le_sum (positiveFiber μ 1 (stage5Edge j))
    μ (fun x _ => isLaw_nonneg μ hμ x) hqmem hrmem hne
  have hmass := stage5_fiber_mass μ hμ hmargin j
  linarith

private theorem stage6Edge_injective : Function.Injective stage6Edge := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

noncomputable def stage5Label (e : Edge) : Fin 6 :=
  if e = (0, 1) then 0 else if e = (0, 2) then 1 else
    if e = (0, 3) then 2 else if e = (1, 2) then 3 else
      if e = (1, 3) then 4 else 5

private theorem stage5Label_spec (e : Edge) (h : e ∈ stage5Edges) :
    stage5Edge (stage5Label e) = e := by
  simp [stage5Edges] at h
  rcases h with h | h | h | h | h | h <;>
    subst e <;> decide

noncomputable def selected6 (μ : History → ℝ) (hμ : IsLaw μ)
    (hmargin : HasUniformStageMarginals μ) (j : Fin 10) : History :=
  Classical.choose (stage6_fiber_nonempty μ hμ hmargin j)

private theorem selected6_mem (μ : History → ℝ) (hμ : IsLaw μ)
    (hmargin : HasUniformStageMarginals μ) (j : Fin 10) :
    selected6 μ hμ hmargin j ∈ positiveFiber μ 2 (stage6Edge j) :=
  Classical.choose_spec (stage6_fiber_nonempty μ hμ hmargin j)

private theorem selected6_genuine (μ : History → ℝ) (hμ : IsLaw μ)
    (hmargin : HasUniformStageMarginals μ) (j : Fin 10) :
    Genuine (selected6 μ hμ hmargin j) := by
  classical
  have hmem := selected6_mem μ hμ hmargin j
  simp only [positiveFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  by_contra hg
  have hz := hμ.2.1 (selected6 μ hμ hmargin j) hg
  linarith [hmem.1]

private theorem selected6_mass (μ : History → ℝ) (hμ : IsLaw μ)
    (hmargin : HasUniformStageMarginals μ) (j : Fin 10)
    (hcard : (positiveFiber μ 2 (stage6Edge j)).card = 1) :
    μ (selected6 μ hμ hmargin j) = 1 / 10 := by
  classical
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
  have hmem := selected6_mem μ hμ hmargin j
  rw [hq] at hmem
  have heq : selected6 μ hμ hmargin j = q := by simpa using hmem
  rw [heq]
  exact stage6_singleton_mass μ hμ hmargin j q hq

/-- At most six stage-6 fibers can consist of exactly one positive history. -/
theorem singleton_stage6_fibers_le_six (μ : History → ℝ) (hμ : IsLaw μ)
    (hmargin : HasUniformStageMarginals μ) :
    (Finset.univ.filter fun j : Fin 10 =>
      (positiveFiber μ 2 (stage6Edge j)).card = 1).card ≤ 6 := by
  classical
  let S : Finset (Fin 10) := Finset.univ.filter fun j =>
    (positiveFiber μ 2 (stage6Edge j)).card = 1
  let row : Fin 10 → Fin 6 := fun j => stage5Label ((selected6 μ hμ hmargin j) 1)
  have hrow (j : Fin 10) :
      stage5Edge (row j) = (selected6 μ hμ hmargin j) 1 := by
    apply stage5Label_spec
    exact genuine_stage5 _ (selected6_genuine μ hμ hmargin j)
  have hinj : ∀ i ∈ S, ∀ j ∈ S, row i = row j → i = j := by
    intro i hi j hj hr
    have hci : (positiveFiber μ 2 (stage6Edge i)).card = 1 := by
      simpa [S] using hi
    have hcj : (positiveFiber μ 2 (stage6Edge j)).card = 1 := by
      simpa [S] using hj
    by_contra hne
    have hqi := selected6_mem μ hμ hmargin i
    have hqj := selected6_mem μ hμ hmargin j
    simp only [positiveFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hqi hqj
    have hqne : selected6 μ hμ hmargin i ≠ selected6 μ hμ hmargin j := by
      intro heq
      apply hne
      apply stage6Edge_injective
      calc
        stage6Edge i = (selected6 μ hμ hmargin i) 2 := hqi.2.symm
        _ = (selected6 μ hμ hmargin j) 2 := congrArg (fun q : History => q 2) heq
        _ = stage6Edge j := hqj.2
    have hi5 : (selected6 μ hμ hmargin i) 1 = stage5Edge (row i) := (hrow i).symm
    have hj5 : (selected6 μ hμ hmargin j) 1 = stage5Edge (row i) := by
      calc
        (selected6 μ hμ hmargin j) 1 = stage5Edge (row j) := (hrow j).symm
        _ = stage5Edge (row i) := congrArg stage5Edge hr.symm
    exact no_two_tenth_weights_same_stage5 μ hμ hmargin (row i)
      (selected6 μ hμ hmargin i) (selected6 μ hμ hmargin j) hqne
      (selected6_mass μ hμ hmargin i hci) (selected6_mass μ hμ hmargin j hcj) hi5 hj5
  have hc : Fintype.card {i // i ∈ S} ≤ Fintype.card (Fin 6) := by
    apply Fintype.card_le_of_injective (fun i : {i // i ∈ S} => row i)
    intro i j h
    apply Subtype.ext
    exact hinj i.1 i.2 j.1 j.2 h
  have hS : S.card ≤ 6 := by simpa using hc
  simpa only [S] using hS

noncomputable def stage6Label (e : Edge) : Fin 10 :=
  if e = (0, 1) then 0 else if e = (0, 2) then 1 else
    if e = (0, 3) then 2 else if e = (0, 4) then 3 else
      if e = (1, 2) then 4 else if e = (1, 3) then 5 else
        if e = (1, 4) then 6 else if e = (2, 3) then 7 else
          if e = (2, 4) then 8 else 9

private theorem stage6Edge_mem (j : Fin 10) : stage6Edge j ∈ stage6Edges := by
  fin_cases j <;> decide

private theorem stage6Label_spec (e : Edge) (h : e ∈ stage6Edges) :
    stage6Edge (stage6Label e) = e := by
  simp [stage6Edges] at h
  rcases h with h | h | h | h | h | h | h | h | h | h <;>
    subst e <;> decide

private theorem stage6Label_edge (j : Fin 10) : stage6Label (stage6Edge j) = j := by
  apply stage6Edge_injective
  exact stage6Label_spec _ (stage6Edge_mem j)

private theorem positive_support_is_genuine (μ : History → ℝ) (hμ : IsLaw μ)
    (q : History) (hp : 0 < μ q) : Genuine q := by
  classical
  by_contra h
  have hz := hμ.2.1 q h
  linarith

theorem supportCard_eq_sum_stage6_fibers (μ : History → ℝ) (hμ : IsLaw μ) :
    supportCard μ = ∑ j : Fin 10, (positiveFiber μ 2 (stage6Edge j)).card := by
  classical
  let S : Finset History := Finset.univ.filter fun q => 0 < μ q
  have hfiber (j : Fin 10) :
      S.filter (fun q => stage6Label (q 2) = j) =
        positiveFiber μ 2 (stage6Edge j) := by
    ext q
    simp only [S, positiveFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hj⟩
      refine ⟨hp, ?_⟩
      have hg := positive_support_is_genuine μ hμ q hp
      have he := stage6Label_spec (q 2) (genuine_stage6 q hg)
      rw [hj] at he
      exact he.symm
    · rintro ⟨hp, he⟩
      refine ⟨hp, ?_⟩
      rw [he, stage6Label_edge]
  have hcard := Finset.card_eq_sum_card_fiberwise
    (f := fun q : History => stage6Label (q 2)) (s := S)
    (t := (Finset.univ : Finset (Fin 10))) (by simp)
  calc
    supportCard μ = S.card := by rfl
    _ = ∑ j : Fin 10, (S.filter fun q => stage6Label (q 2) = j).card := by
      simpa using hcard
    _ = ∑ j : Fin 10, (positiveFiber μ 2 (stage6Edge j)).card := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hfiber]

private theorem ten_bucket_count (d : Fin 10 → ℕ)
    (hpos : ∀ j, 1 ≤ d j)
    (hsingle : (Finset.univ.filter fun j => d j = 1).card ≤ 6) :
    14 ≤ ∑ j, d j := by
  classical
  have hsum : 20 ≤ (∑ j : Fin 10, d j) +
      (Finset.univ.filter fun j => d j = 1).card := by
    calc
      20 = ∑ _j : Fin 10, 2 := by simp
      _ ≤ ∑ j : Fin 10, (d j + if d j = 1 then 1 else 0) := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with hj <;> have := hpos j <;> omega
      _ = (∑ j : Fin 10, d j) +
          (Finset.univ.filter fun j => d j = 1).card := by
        rw [Finset.sum_add_distrib]
        simp
  omega

/-- Every real-weight uniform law on genuine histories has at least 14 atoms. -/
theorem uniform_support_lower_bound (μ : History → ℝ) (hμ : IsLaw μ)
    (hmargin : HasUniformStageMarginals μ) : 14 ≤ supportCard μ := by
  classical
  let d : Fin 10 → ℕ := fun j => (positiveFiber μ 2 (stage6Edge j)).card
  have hd : ∀ j, 1 ≤ d j := by
    intro j
    exact Finset.card_pos.mpr (stage6_fiber_nonempty μ hμ hmargin j)
  have hsingle : (Finset.univ.filter fun j => d j = 1).card ≤ 6 := by
    simpa [d] using singleton_stage6_fibers_le_six μ hμ hmargin
  have hcount := ten_bucket_count d hd hsingle
  rw [supportCard_eq_sum_stage6_fibers μ hμ]
  exact hcount

private def witnessHistory : Fin 14 → History := ![
  ![(0,1), (0,2), (1,3)],
  ![(0,1), (0,3), (0,4)],
  ![(0,1), (1,2), (0,3)],
  ![(0,1), (1,3), (3,4)],
  ![(0,2), (0,1), (0,4)],
  ![(0,2), (0,3), (1,2)],
  ![(0,2), (1,2), (0,1)],
  ![(0,2), (2,3), (0,1)],
  ![(0,2), (2,3), (2,4)],
  ![(1,2), (0,1), (1,4)],
  ![(1,2), (0,1), (2,3)],
  ![(1,2), (0,2), (2,3)],
  ![(1,2), (1,3), (0,2)],
  ![(1,2), (2,3), (3,4)]]

private noncomputable def witnessWeight : Fin 14 → ℝ := ![
  3/30, 2/30, 3/30, 2/30, 1/30, 3/30, 2/30,
  1/30, 3/30, 3/30, 1/30, 2/30, 3/30, 1/30]

private noncomputable def witnessLaw (q : History) : ℝ :=
  ∑ i : Fin 14, if q = witnessHistory i then witnessWeight i else 0

private theorem witnessHistory_genuine (i : Fin 14) : Genuine (witnessHistory i) := by
  fin_cases i <;> (unfold Genuine; decide)

private theorem witnessWeight_pos (i : Fin 14) : 0 < witnessWeight i := by
  fin_cases i <;> norm_num [witnessWeight]

private theorem witnessHistory_injective : Function.Injective witnessHistory := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

private theorem witness_sum (f : History → ℝ) :
    (∑ q : History, witnessLaw q * f q) =
      ∑ i : Fin 14, witnessWeight i * f (witnessHistory i) := by
  classical
  simp_rw [witnessLaw, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, zero_mul]
  simp

private theorem witness_isLaw : IsLaw witnessLaw := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro q _
    unfold witnessLaw
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> simp [le_of_lt (witnessWeight_pos i)]
  · intro q hq
    unfold witnessLaw
    apply Finset.sum_eq_zero
    intro i _
    have hn : q ≠ witnessHistory i := by
      intro h
      subst q
      exact hq (witnessHistory_genuine i)
    simp [hn]
  · have hs := witness_sum (fun _ => 1)
    simp only [mul_one] at hs
    rw [hs]
    norm_num [witnessWeight, Fin.sum_univ_succ]

private theorem witness_marginals : HasUniformStageMarginals witnessLaw := by
  intro i
  unfold barycenter
  rw [witness_sum]
  have h1 : (1 : Fin 3) = Fin.succ (0 : Fin 2) := by decide
  have h2 : (2 : Fin 3) = Fin.succ (Fin.succ (0 : Fin 1)) := by decide
  fin_cases i <;>
    norm_num [uniformTarget, vertexVector, coordinate,
      witnessWeight, witnessHistory, Fin.sum_univ_succ, Fin.ext_iff] <;>
    simp only [h1, h2, Matrix.cons_val_succ, Matrix.cons_val_zero] <;>
    norm_num [Fin.ext_iff]

private theorem witness_support : supportCard witnessLaw = 14 := by
  classical
  have hset : (Finset.univ.filter fun q : History => 0 < witnessLaw q) =
      Finset.univ.image witnessHistory := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      by_contra h
      push_neg at h
      have hz : witnessLaw q = 0 := by
        unfold witnessLaw
        apply Finset.sum_eq_zero
        intro i _
        have hn : q ≠ witnessHistory i := by
          intro he
          exact h i he.symm
        simp [hn]
      linarith
    · rintro ⟨i, _, rfl⟩
      unfold witnessLaw
      apply Finset.sum_pos'
      · intro j _
        split_ifs <;> simp [le_of_lt (witnessWeight_pos j)]
      · exact ⟨i, Finset.mem_univ _, by simp [witnessWeight_pos i]⟩
  rw [supportCard, hset, Finset.card_image_of_injective _ witnessHistory_injective]
  simp
end GenuineP6UniformMinimumSupport

open GenuineP6UniformMinimumSupport

theorem solution : MinimumSupportClaim := by
  constructor
  · exact ⟨witnessLaw, witness_isLaw, witness_marginals, witness_support⟩
  · exact uniform_support_lower_bound
