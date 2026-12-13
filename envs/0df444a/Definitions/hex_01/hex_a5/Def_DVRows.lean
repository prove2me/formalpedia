-- Prove2me | Definitions.hex_01.hex_a5.Def_DVRows
-- name    : DVRows
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T03:09:29.927716+00:00
-- url     : https://prove2.me/theorems/01a53b4d-4a30-5e66-9457-9074bcd04d74
-- title:
--   Entropy accounting for rows sampled without replacement
-- statement:
--   A probability vector is decomposed into a mixture of uniform laws. Conditional distributions on transcript fibers quantify the information available about a fresh row. These estimates control weighted queries after averaging over transcripts.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.Bell, CapacityGap.SMMixtureRows, CapacityGap.SMUniformRowsSampling, CapacityGap.SMRowTranscript.

import Definitions.hex_f6.hex_02.Def_DVGeometry
import Definitions.hex_c2.hex_7a.Def_ECBase03
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

section

/- CapacityGap.Bell -/
namespace Nonadditivity.Bell

open Finset

noncomputable def uniformOn {G : Type*} [DecidableEq G] (S : Finset G) (y : G) : ℝ :=
  if y ∈ S then (S.card : ℝ)⁻¹ else 0

theorem uniform_sums_one {G : Type*} [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : S.Nonempty) : ∑ y, uniformOn S y = 1 := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  simp [uniformOn, hn]

end Nonadditivity.Bell

end

section

/- CapacityGap.SMMixtureRows -/
noncomputable section
namespace Nonadditivity.SMRows
open Entropy Finset
open scoped Classical BigOperators

private theorem cross_entropy {X : Type*} [Fintype X] (w r : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (hr : ∀ x, 0 < r x) (ht : ∑ x, r x ≤ 1) :
    shannon w ≤ ∑ x, w x * (-Real.log (r x)) := by
  have term (x : X) : -(w x * Real.log (w x)) ≤
      w x * (-Real.log (r x)) + (r x - w x) := by
    rcases (hw x).eq_or_lt with hz | hx
    · simp [← hz, (hr x).le]
    · have h := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (hr x) hx)) hx.le
      simp only [Real.log_div (hr x).ne' hx.ne', mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at h
      linarith
  have h := sum_le_sum (fun x (_ : x ∈ univ) => term x)
  rw [sum_neg_distrib, sum_add_distrib, sum_sub_distrib, hs] at h
  unfold shannon
  linarith

private theorem telescope (z : ℕ → ℝ) {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, if i.val ≤ j.val then z j.val - z (j.val+1) else 0) = z i.val - z n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if i.val ≤ j then z j - z (j+1) else 0)]
  rw [← sum_filter]
  have filter : (range n).filter (i.val ≤ ·) = Ico i.val n := by
    ext j
    simp [and_comm]
  rw [filter, sum_Ico_eq_sub _ i.isLt.le, sum_range_sub', sum_range_sub']
  ring

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

/-- Decompose a finite law into uniform laws on nonempty sets, with explicit
harmonic overhead in the weighted logarithms of their cardinalities. -/
theorem prefix_mixture (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) :
    ∃ (S : Fin (Fintype.card X) → Finset X) (t : Fin (Fintype.card X) → ℝ),
      (∀ j, (S j).Nonempty) ∧ (∀ j, 0 ≤ t j) ∧ (∑ j, t j = 1) ∧
      (∀ x, w x = ∑ j, t j * Bell.uniformOn (S j) x) ∧
      shannon w ≤ (∑ j, t j * Real.log (S j).card) +
        Real.log (1 + Real.log (Fintype.card X)) := by
  classical
  let n := Fintype.card X
  have hn : 0 < n := Fintype.card_pos
  let idx := (Fintype.equivFin X).symm
  let e : Fin n ≃ X := (Tuple.sort (fun i => -w (idx i))).trans idx
  have order : Antitone (w ∘ e) := by
    intro i j hij
    have h := Tuple.monotone_sort (fun i => -w (idx i)) hij
    change -w (e i) ≤ -w (e j) at h
    exact neg_le_neg_iff.mp h
  let S (j : Fin n) := (Iic j).map e.toEmbedding
  have mem (j : Fin n) (x : X) : x ∈ S j ↔ e.symm x ≤ j := by
    simp [S, mem_map_equiv]
  have card (j : Fin n) : (S j).card = j.val+1 := by simp [S, Fin.card_Iic]
  have nonemptyS (j : Fin n) : (S j).Nonempty := card_pos.mp (by rw [card]; omega)
  let z (j : ℕ) := if h : j < n then w (e ⟨j,h⟩) else 0
  let t (j : Fin n) := ((j.val+1 : ℕ) : ℝ) * (z j.val - z (j.val+1))
  have nonneg (j : Fin n) : 0 ≤ t j := by
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    by_cases h : j.val+1 < n
    · simpa [z,j.isLt,h] using! order (show j ≤ (⟨j.val+1,h⟩ : Fin n) from by simp [Fin.le_def])
    · simp [z,j.isLt,h,hw]
  have mix (x : X) : w x = ∑ j, t j * Bell.uniformOn (S j) x := by
    calc
      w x = z (e.symm x).val - z n := by simp [z,(e.symm x).isLt]
      _ = ∑ j : Fin n, if (e.symm x).val ≤ j.val then z j.val - z (j.val+1) else 0 :=
        (telescope z (e.symm x)).symm
      _ = ∑ j, t j * Bell.uniformOn (S j) x := by
        apply sum_congr rfl
        intro j _
        by_cases hi : e.symm x ≤ j
        · simp only [Bell.uniformOn, if_pos ((mem j x).mpr hi), if_pos (Fin.le_def.mp hi), card, t]
          field_simp
        · have hm : x ∉ S j := fun hx => hi ((mem j x).mp hx)
          simp [Bell.uniformOn, hm, show ¬ (e.symm x).val ≤ j.val from hi]
  have total : ∑ j, t j = 1 := calc
    _ = ∑ j, t j * ∑ x, Bell.uniformOn (S j) x := by simp [Bell.uniform_sums_one _ (nonemptyS _)]
    _ = ∑ x, w x := by simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun x _ => (mix x).symm
    _ = 1 := hs
  let rank (x : X) : ℝ := ((e.symm x).val+1 : ℕ)
  let C := 1 + Real.log n
  have rankpos (x : X) : 0 < rank x := by dsimp [rank]; positivity
  have cpos : 0 < C := by
    have h := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    dsimp [C]; linarith
  have harmonic_sum : ∑ x, (rank x)⁻¹ ≤ C := calc
    _ = ∑ j : Fin n, (((j.val+1 : ℕ) : ℝ))⁻¹ := by
      rw [← e.sum_comp (fun x => (rank x)⁻¹)]
      simp [rank]
    _ = (harmonic n : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ((↑(j+1) : ℝ))⁻¹)]
      simp [harmonic]
    _ ≤ C := harmonic_le_one_add_log n
  have subprob : ∑ x, (rank x)⁻¹ / C ≤ 1 := by
    rw [← sum_div]
    exact (div_le_one cpos).mpr harmonic_sum
  have entropy := cross_entropy w (fun x => (rank x)⁻¹ / C) hw hs
    (fun x => div_pos (inv_pos.mpr (rankpos x)) cpos) subprob
  have overhead : shannon w ≤ (∑ x, w x * Real.log (rank x)) + Real.log C := by
    calc
      _ ≤ ∑ x, w x * (-Real.log ((rank x)⁻¹ / C)) := entropy
      _ = _ := by
        simp_rw [Real.log_div (inv_ne_zero (rankpos _).ne') cpos.ne', Real.log_inv]
        simp [neg_sub, mul_add, sub_neg_eq_add, sum_add_distrib, ← sum_mul, hs, add_comm]
  have within (j : Fin n) (x : X) : Bell.uniformOn (S j) x * Real.log (rank x) ≤
      Bell.uniformOn (S j) x * Real.log (S j).card := by
    by_cases hx : x ∈ S j
    · apply mul_le_mul_of_nonneg_left _ (by simp [Bell.uniformOn,hx])
      apply Real.log_le_log (rankpos x)
      rw [card]
      dsimp [rank]
      exact_mod_cast Nat.succ_le_succ (mem j x |>.mp hx)
    · simp [Bell.uniformOn,hx]
  refine ⟨S,t,nonemptyS,nonneg,total,mix,overhead.trans (add_le_add_left ?_ _)⟩
  calc
    _ = ∑ j, t j * ∑ x, Bell.uniformOn (S j) x * Real.log (rank x) := by
      simp_rw [mix, sum_mul, mul_sum, ← mul_assoc]; rw [sum_comm]
    _ ≤ ∑ j, t j * ∑ x, Bell.uniformOn (S j) x * Real.log (S j).card :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => within j x)) (nonneg j)
    _ = _ := by
      simp_rw [← sum_mul, Bell.uniform_sums_one _ (nonemptyS _), one_mul]
      rfl

omit [Fintype X] [Nonempty X] in
/-- Uniform laws on finite sets are nonnegative, including off the support. -/
theorem uniformOn_nonneg (S : Finset X) (x : X) : 0 ≤ Bell.uniformOn S x := by
  unfold Bell.uniformOn
  split <;> positivity

end Nonadditivity.SMRows

end
end

section

/- CapacityGap.SMUniformRowsSampling -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset PosteriorEntropy
open scoped Classical

variable {X Y : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ}

/-- Sum over answers and average over a fresh uniform row. Iterating this
operator samples the rows independently, including repetitions. -/
def freshRow (f : Fin q → X → Y) : Module.End ℝ (Finset X → ℝ) where
  toFun g s := (∑ i, ∑ y, g (cell s (f i) y)) / q
  map_add' u v := by ext s; simp [Finset.sum_add_distrib, add_div]
  map_smul' c u := by ext s; simp [← Finset.mul_sum]; ring

theorem freshRow_mono (f : Fin q → X → Y) {a b : Finset X → ℝ} (h : a ≤ b) :
    freshRow f a ≤ freshRow f b := by
  intro s
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun i _ => sum_le_sum fun y _ => h _

private theorem pow_mono (f : Fin q → X → Y) (j : ℕ) {a b : Finset X → ℝ}
    (h : a ≤ b) : (freshRow f ^ j) a ≤ (freshRow f ^ j) b := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [pow_succ']
    exact freshRow_mono f ih

/-- Summation of a per-word observable survives every possible prefix
partition. In particular the total mass and per-row test costs telescope. -/
theorem freshRow_sum (f : Fin q → X → Y) (hq : 0<q) (u : X → ℝ) :
    freshRow f (fun s => ∑ x ∈ s, u x) = fun s => ∑ x ∈ s, u x := by
  ext s
  change (∑ i, ∑ y, ∑ x ∈ cell s (f i) y, u x) / q = _
  simp [cell_sum, hq.ne']

private theorem pow_sum (f : Fin q → X → Y) (hq : 0<q) (u : X → ℝ) (j : ℕ) :
    (freshRow f ^ j) (fun s => ∑ x ∈ s, u x) = fun s => ∑ x ∈ s, u x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, Module.End.mul_apply, freshRow_sum f hq, ih]

private theorem pow_const (f : Fin q → X → Y) (hq : 0<q) (c : ℝ) (j : ℕ) :
    (freshRow f ^ j) (fun _ => c) = fun _ => (Fintype.card Y : ℝ)^j * c := by
  induction j with
  | zero => ext; simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    ext s
    change (∑ _ : Fin q, ∑ _ : Y, (Fintype.card Y : ℝ)^j*c) / q = _
    simp [pow_succ, hq.ne']
    ring

/-- At depth j there are at most |Y|^j possible answer cells for fixed
drawn rows. A constant loss per small cell therefore costs at most that
many copies of the loss. -/
theorem independent_rows_difference (f : Fin q → X → Y) (hq : 0<q)
    (information : Finset X → ℝ)
    (cost : X → ℝ) (gain penalty : ℝ)
    (one : ∀ s, (∑ x ∈ s, (gain-cost x)) - penalty ≤
      information s - freshRow f information s)
    (s : Finset X) (ℓ : ℕ) (rate : ℝ)
    (small : ∀ j < ℓ, (Fintype.card Y : ℝ)^j * penalty ≤ (gain-rate)*s.card) :
    (ℓ : ℝ) * ((s.card : ℝ)*rate - ∑ x ∈ s, cost x) ≤ information s - (freshRow f ^ ℓ) information s := by
  have atDepth (j : ℕ) (hj : j < ℓ) :
      (s.card : ℝ)*rate - ∑ x ∈ s, cost x ≤
        (freshRow f ^ j) information s - (freshRow f ^ (j+1)) information s := by
    have h := pow_mono f j (a := (fun u => ∑ x ∈ u, (gain - cost x)) - (fun _ => penalty))
      (b := information - freshRow f information) one s
    simp only [map_sub, Pi.sub_apply, pow_sum f hq, pow_const f hq] at h
    rw [pow_succ, Module.End.mul_apply]
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
    linarith only [h, small j hj]
  have telescope (j : ℕ) (hj : j ≤ ℓ) :
      (j : ℝ)*((s.card : ℝ)*rate - ∑ x ∈ s, cost x) ≤
        information s - (freshRow f ^ j) information s := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := ih (by omega)
      have next := atDepth j (by omega)
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [h,next]
  exact telescope ℓ le_rfl

end Nonadditivity.SMUniformRows

end
end

section

/- CapacityGap.SMRowTranscript -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset PosteriorEntropy
open scoped Classical
variable {X Y : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ}

/-- The answer tuple to one specified (possibly repeating) list of rows. -/
def answers (f : Fin q → X → Y) {ℓ : ℕ} (r : Fin ℓ → Fin q) (x : X) : Fin ℓ → Y :=
  fun j => f (r j) x

/-- Words consistent with all answers to the specified tuple of rows. -/
def transcriptFiber (f : Fin q → X → Y) {ℓ : ℕ} (s : Finset X)
    (r : Fin ℓ → Fin q) (a : Fin ℓ → Y) : Finset X :=
  s.filter fun x => ∀ j, f (r j) x = a j

private theorem tuples {Z : Type*} [Fintype Z] {ℓ : ℕ} (u : (Fin (ℓ+1) → Z) → ℝ) :
    (∑ r,u r) = ∑ i,∑ t : Fin ℓ → Z,u (Fin.cons i t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (ℓ+1) => Z)).sum_comp u,Fintype.sum_prod_type]
  rfl

/-- An iteration of the fresh-row operator is exactly the uniform product
measure on ordered row samples with replacement. Answer cells are summed
inside each fixed row tuple. The observable carries its own cell weight. -/
theorem freshRow_transcripts (f : Fin q → X → Y) (ℓ : ℕ) (u : Finset X → ℝ) (s : Finset X) :
    (freshRow f ^ ℓ) u s =
      (∑ r : Fin ℓ → Fin q,∑ a : Fin ℓ → Y,u (transcriptFiber f s r a)) / (q:ℝ)^ℓ := by
  induction ℓ generalizing s with
  | zero => simp [transcriptFiber]
  | succ ℓ ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (∑ i,∑ y,(freshRow f ^ ℓ) u (cell s (f i) y)) / q = _
    simp_rw [ih]
    have fiber (i) (r : Fin ℓ → Fin q) (y) (a : Fin ℓ → Y) :
        transcriptFiber f s (Fin.cons i r) (Fin.cons y a) =
          transcriptFiber f (cell s (f i) y) r a := by
      ext x
      simp only [transcriptFiber,cell,mem_filter,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
      tauto
    rw [tuples (fun r => ∑ a,u (transcriptFiber f s r a))]
    simp_rw [tuples (fun a => u (transcriptFiber f s (Fin.cons _ _) a)),fiber]
    simp only [← sum_div,div_div,pow_succ]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s:=univ) (t:=univ)]

end Nonadditivity.SMUniformRows

end
end

section

/- CapacityGap.SMUniformRowsQuantum -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy Channels PosteriorEntropy
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]

omit [Fintype X] in
theorem uniform_nonneg (s : Finset X) (x : X) : 0 ≤ Bell.uniformOn s x := by
  unfold Bell.uniformOn
  split <;> positivity

theorem uniform_average (s : Finset X) (g : X → ℝ) :
    (∑ x, Bell.uniformOn s x * g x) = (∑ x ∈ s, g x) / s.card := by
  simp [Bell.uniformOn, ite_mul, inv_mul_eq_div, ← Finset.sum_div]

omit [Fintype X] [DecidableEq X] in
private theorem counting_mass (s : Finset X) : TreeBudget.mass (fun _ => (1 : ℝ)) s = s.card := by
  simp [TreeBudget.mass]

/-- The Holevo information times the number of words in a prefix fiber. -/
def fiberInformation (ρ : X → DensityMatrix d) (s : Finset X) : ℝ :=
  s.card * (posterior (fun _ => 1) (fun _ => zero_le_one) ρ s).vonNeumann -
    ∑ x ∈ s, (ρ x).vonNeumann

private theorem uniform_posterior (ρ : X → DensityMatrix d) (s : Finset X) (hs : s.Nonempty) :
    posterior (fun _ => 1) (fun _ => zero_le_one) ρ s =
      DensityMatrix.mixture (Bell.uniformOn s) (uniform_nonneg s) (Bell.uniform_sums_one s hs) ρ := by
  apply DensityMatrix.ext
  have h : 0 < TreeBudget.mass (fun _ => (1 : ℝ)) s := by
    rw [counting_mass]
    exact_mod_cast hs.card_pos
  simp only [posterior, dif_pos h, DensityMatrix.mixture_matrix]
  simp only [counting_mass, one_div]
  rw [Finset.sum_coe_sort s (fun x => (((s.card : ℝ)⁻¹ : ℝ) : ℂ) • (ρ x).matrix)]
  simp [Bell.uniformOn, apply_ite Complex.ofReal, ite_smul]

theorem fiberInformation_uniform (ρ : X → DensityMatrix d) (s : Finset X) (hs : s.Nonempty) :
    fiberInformation ρ s = s.card *
      ((DensityMatrix.mixture (Bell.uniformOn s) (uniform_nonneg s) (Bell.uniform_sums_one s hs) ρ).vonNeumann
      - ∑ x, Bell.uniformOn s x * (ρ x).vonNeumann) := by
  rw [fiberInformation, uniform_posterior ρ s hs, uniform_average]
  field_simp [show (s.card : ℝ) ≠ 0 by exact_mod_cast hs.card_pos.ne']

theorem fiberInformation_nonneg (ρ : X → DensityMatrix d) (s : Finset X) :
    0 ≤ fiberInformation ρ s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [fiberInformation]
  · rw [fiberInformation_uniform ρ s hs]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
      (EntropyMixtures.densityMatrix_mixture_entropy_concave _ _ _ _))

end Nonadditivity.SMUniformRows

end
end

section

/- CapacityGap.SMUniformRowsConditional -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Entropy Channels PosteriorEntropy Finset
open FlagEntropy (toState toState_entropy)
open scoped Classical Matrix NNReal

variable {X Y d : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype d] [DecidableEq d] [Nonempty d]

private abbrev average {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (ρ : X → DensityMatrix D) (s : Finset X) : DensityMatrix D :=
  posterior (fun _ => 1) (fun _ => zero_le_one) ρ s

private theorem count_mass (s : Finset X) : TreeBudget.mass (fun _ => (1 : ℝ)) s = s.card := by
  simp [TreeBudget.mass]

private theorem positive_mass (s : Finset X) (hs : s.Nonempty) :
    0 < TreeBudget.mass (fun _ => (1:ℝ)) s := by rw [count_mass]; exact_mod_cast hs.card_pos

omit [Fintype Y] [Nonempty Y] in
private theorem scale_prob (s : Finset X) (hs : s.Nonempty) (f : X → Y) (y : Y) :
    (s.card:ℝ)*prob (fun _ => 1) s f y = (cell s f y).card := by
  simpa only [count_mass] using! weighted_probability _ s f (positive_mass s hs) y

/-- The classical basis label is adjoined to each word's original matrix. -/
private def tagged (f : X → Y) (ρ : X → DensityMatrix d) (x : X) : DensityMatrix (Y × d) :=
  let τ := (QIT.Classical.basisState (f x)).prod (toState (ρ x))
  ⟨τ.matrix,τ.pos,τ.trace_eq_one⟩

omit [Nonempty Y] [Nonempty d] in
private theorem tag_entry (f : X → Y) (ρ : X → DensityMatrix d) (x : X) (a b : Y) (i j : d) :
    (tagged f ρ x).matrix (a,i) (b,j) =
      if f x = a ∧ f x = b then (ρ x).matrix i j else 0 := by
  simp [tagged, QIT.Classical.basisState_prod_matrix_apply,Matrix.single_apply,ite_mul,toState]

private theorem avg_entry {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (ρ : X → DensityMatrix D) (s : Finset X) (i j : D) :
    (s.card:ℂ)*(average ρ s).matrix i j = ∑ x ∈ s, (ρ x).matrix i j := by
  have h := congrArg (fun A : Matrix D D ℂ => A i j)
    (weighted_posterior (fun _ => 1) (fun _ => zero_le_one) ρ s)
  simpa only [count_mass, Complex.ofReal_natCast, Complex.ofReal_one, one_smul,
    Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul] using h

private def ensemble {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (ρ : X → DensityMatrix D) (s : Finset X) (hs : s.Nonempty) (f : X → Y) : QIT.Ensemble Y D where
  probs y := ⟨_, prob_pos _ (fun _ => zero_le_one) s f y⟩
  weights_sum := by
    apply NNReal.eq
    erw [NNReal.coe_sum]
    exact prob_sum _ _ _ (positive_mass s hs)
  states y := toState (average ρ (cell s f y))

omit [Nonempty Y] in
private theorem avg_ensemble {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (ρ : X → DensityMatrix D) (s : Finset X) (hs : s.Nonempty) (f : X → Y) :
    (ensemble ρ s hs f).averageState = toState (average ρ s) := by
  apply QIT.State.ext
  rw [QIT.Ensemble.averageState_matrix]
  change _ = (posterior (fun _ => 1) (fun _ => zero_le_one) ρ s).matrix
  rw [← average_children _ _ ρ s f (positive_mass s hs)]
  ext i j : 1
  simp [ensemble, toState, DensityMatrix.mixture_matrix,Matrix.sum_apply, Matrix.smul_apply,
    NNReal.smul_def, Complex.real_smul]
  rfl

private theorem cq_ensemble (f : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) (hs : s.Nonempty) :
    toState (average (tagged f ρ) s) = (ensemble ρ s hs f).cqState := by
  apply QIT.State.ext
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  change (average (tagged f ρ) s).matrix (a,i) (b,j) =
    QIT.Classical.block (ensemble ρ s hs f).cqState.matrix a b i j
  have hsc : (s.card:ℂ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  apply mul_left_cancel₀ hsc
  rw [avg_entry]
  by_cases hab : a=b
  · subst b
    rw [QIT.Classical.cqState_block_self]
    change _ = (s.card:ℂ)*((prob (fun _ => 1) s f a :ℂ)*(average ρ (cell s f a)).matrix i j)
    have scale := congrArg Complex.ofReal (scale_prob s hs f a)
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast] at scale
    rw [← mul_assoc,scale,avg_entry]
    simp [tag_entry,cell,Finset.sum_filter]
  · rw [QIT.Classical.cqState_block_ne _ hab]
    change _ = (s.card:ℂ)*0
    rw [mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    rw [tag_entry, if_neg (fun h => hab (h.1.symm.trans h.2))]

/-- Fiber size times H(Y|Z) in nats, where the cq state is formed on the
original word-conditioned quantum register. Empty fibers contribute zero. -/
def rowConditional (f : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) : ℝ :=
  s.card * ((toState (average (tagged f ρ) s)).conditionalEntropy * Real.log 2)

omit [Nonempty Y] in
private theorem avg_weighted_entropy (f : X → Y) (ρ : X → DensityMatrix d)
    (s : Finset X) (hs : s.Nonempty) :
    (s.card:ℝ)*(∑ y, prob (fun _ => 1) s f y * (average ρ (cell s f y)).vonNeumann) =
      ∑ y, (cell s f y).card*(average ρ (cell s f y)).vonNeumann := by
  simp only [Finset.mul_sum,←mul_assoc,scale_prob s hs]

/-- The classical entropy of one answer less the corresponding gain of
Holevo information is its conditional entropy given Z. -/
theorem rowConditional_eq (f : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) :
    rowConditional f ρ s = s.card * shannon (prob (fun _ => 1) s f) -
      (fiberInformation ρ s - ∑ y, fiberInformation ρ (cell s f y)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [rowConditional,fiberInformation,cell]
  rw [rowConditional,cq_ensemble f ρ s hs,QIT.State.conditionalEntropy_eq,
    QIT.Ensemble.cqState_marginalB_eq_averageState,avg_ensemble,QIT.cqState_vonNeumann]
  change (s.card:ℝ)*(((-(∑ y, QIT.xlog2 (prob (fun _ => 1) s f y))) +
      (∑ y, prob (fun _ => 1) s f y*(toState (average ρ (cell s f y))).vonNeumann) -
      (toState (average ρ s)).vonNeumann)*Real.log 2) = _
  rw [sub_mul,add_mul,FlagEntropy.shannon_bits_to_nats,Finset.sum_mul,toState_entropy]
  simp only [mul_assoc,toState_entropy, fiberInformation,Finset.sum_sub_distrib,cell_sum]
  linarith only [avg_weighted_entropy f ρ s hs]

/-- Quantum strong subadditivity: revealing a previous classical answer can
only decrease the mean conditional entropy of the next answer. -/
theorem conditional_split (f g : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) :
    (∑ u, rowConditional f ρ (cell s g u)) ≤ rowConditional f ρ s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [rowConditional,cell]
  have conc := QIT.State.conditionalEntropy_concave (ensemble (tagged f ρ) s hs g)
  rw [avg_ensemble] at conc
  let c (z : Finset X) := (toState (average (tagged f ρ) z)).conditionalEntropy
  change (∑ y, prob (fun _ => 1) s g y*c (cell s g y)) ≤ c s at conc
  have scale := mul_le_mul_of_nonneg_left conc (Nat.cast_nonneg (α:=ℝ) s.card)
  simp only [Finset.mul_sum,←mul_assoc,scale_prob s hs] at scale
  have z := mul_le_mul_of_nonneg_right scale (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  simpa only [Finset.sum_mul,mul_assoc,rowConditional,c] using! z

end Nonadditivity.SMUniformRows

end
end

section

/- CapacityGap.SMUniformRowsDepth -/
noncomputable section
namespace Nonadditivity.SMUniformRows

/-- The integer logarithm is the floor used in Step 2. At every preceding
depth, the list budget times the number of possible prefixes is at most M/p. -/
theorem query_depth {p B M b : ℕ} (hp : 1 < p) (hB : 0 < B) (hM : 0 < M)
    (hwords : M ≤ p ^ b) :
    ∃ ℓ ≤ b, Real.log M - Real.log (B:ℝ) - Real.log p ≤ ℓ * Real.log p ∧
      ∀ j < ℓ, p^j * B * p ≤ M := by
  let ℓ := Nat.log p (M/B)
  have above : M < p^(ℓ+1)*B :=
    (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_pow_succ_log_self hp _)
  have below (h : 0 < ℓ) : p^ℓ*B ≤ M := by
    apply (Nat.le_div_iff_mul_le hB).mp
    apply Nat.pow_log_le_self
    intro hz
    simp [ℓ, hz] at h
  refine ⟨ℓ, ?_, ?_, ?_⟩
  · by_cases h : 0 < ℓ
    · apply (Nat.pow_le_pow_iff_right hp).mp
      exact (Nat.le_mul_of_pos_right _ hB).trans ((below h).trans hwords)
    · omega
  · have logBound := Real.log_le_log (show (0 : ℝ) < M by exact_mod_cast hM)
      (show (M : ℝ) ≤ (p:ℝ)^(ℓ+1)*B by exact_mod_cast above.le)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_succ] at logBound
    linarith only [logBound]
  · intro j hj
    have h := Nat.pow_le_pow_right (by omega : 0 < p) (show j+1 ≤ ℓ by omega)
    calc p^j*B*p = p^(j+1)*B := by rw [pow_succ]; ring
         _ ≤ p^ℓ*B := Nat.mul_le_mul_right B h
         _ ≤ M := below (by omega)

end Nonadditivity.SMUniformRows

end
end

section

/- CapacityGap.SMUniformRowsSSA -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Entropy Finset PosteriorEntropy
open scoped Classical

variable {X Y d : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype d] [DecidableEq d] [Nonempty d] {q : ℕ}

private def conditionalWord (ρ : X → DensityMatrix d) (s : Finset X) : ℝ :=
  weightedEntropy (fun _ => 1) s - fiberInformation ρ s

private theorem conditional_drop (f : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) :
    rowConditional f ρ s = conditionalWord ρ s - ∑ y, conditionalWord ρ (cell s f y) := by
  rw [rowConditional_eq]
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [conditionalWord,weightedEntropy,TreeBudget.mass,fiberInformation,cell]
  have h : 0 < TreeBudget.mass (fun _ => (1:ℝ)) s := by
    simpa [TreeBudget.mass] using! hs.card_pos
  have hc := entropy_chain (fun _ => 1) s f h
  have count : TreeBudget.mass (fun _ => (1:ℝ)) s = s.card := by simp [TreeBudget.mass]
  rw [count] at hc
  simp only [conditionalWord,Finset.sum_sub_distrib]
  linarith only [hc]

private def meanConditional (f : Fin q → X → Y) (ρ : X → DensityMatrix d) (s : Finset X) :=
  (∑ i, rowConditional (f i) ρ s) / (q:ℝ)

private theorem mean_drop (f : Fin q → X → Y) (hq : 0 < q) (ρ : X → DensityMatrix d) :
    freshRow f (conditionalWord ρ) = conditionalWord ρ - meanConditional f ρ := by
  ext s
  change (∑ i,∑ y,conditionalWord ρ (cell s (f i) y)) / q =
    conditionalWord ρ s - (∑ i, rowConditional (f i) ρ s)/q
  simp only [conditional_drop,Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,sub_div]
  field_simp [show (q:ℝ)≠0 by exact_mod_cast hq.ne']
  ring

private theorem mean_ssa (f : Fin q → X → Y) (hq : 0 < q) (ρ : X → DensityMatrix d) :
    freshRow f (meanConditional f ρ) ≤ meanConditional f ρ := by
  intro s
  change (∑ i,∑ y,(∑ k,rowConditional (f k) ρ (cell s (f i) y))/q) /q ≤ (∑ k,rowConditional (f k) ρ s)/q
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [← Finset.sum_div]
  apply (div_le_iff₀ (show (0:ℝ)<q by exact_mod_cast hq)).mpr
  calc
    _ ≤ ∑ _ : Fin q, ∑ k,rowConditional (f k) ρ s := by
        apply Finset.sum_le_sum
        intro i _
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun k _ => conditional_split (f k) (f i) ρ s
    _ = _ := by simp [mul_comm]

/-- H(Y_R|Z,R) times the word count, with R sampled uniformly with
replacement, is at most ℓ times the uniform mean one-row conditional entropy.
Each conditional entropy in this inequality is evaluated on a cq matrix. -/
theorem transcript_conditional_le (f : Fin q → X → Y) (hq : 0 < q) (ρ : X → DensityMatrix d)
    (s : Finset X) (ℓ : ℕ) :
    (∑ r : Fin ℓ → Fin q, rowConditional (fun x j => f (r j) x) ρ s)/(q:ℝ)^ℓ ≤
      (ℓ:ℝ)*((∑ i,rowConditional (f i) ρ s)/q) := by
  let P := conditionalWord ρ
  let C := meanConditional f ρ
  have ssa : freshRow f C ≤ C := mean_ssa f hq ρ
  have monotone (j : ℕ) : (freshRow f ^ j) C ≤ C := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [pow_succ']; exact (freshRow_mono f ih).trans ssa
  have telescope (j : ℕ) : P s - (freshRow f ^ j) P s ≤ (j:ℝ)*C s := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,Module.End.mul_apply,show freshRow f P = P-C from mean_drop f hq ρ,
        map_sub,Pi.sub_apply,Nat.cast_succ,add_mul,one_mul]
      linarith only [ih,monotone j s]
  have fibers (r : Fin ℓ → Fin q) (a : Fin ℓ → Y) :
      cell s (fun x j => f (r j) x) a = transcriptFiber f s r a := by
    ext x
    simp only [cell,transcriptFiber,Finset.mem_filter,funext_iff]
  have total : (∑ r : Fin ℓ → Fin q,rowConditional (fun x j => f (r j) x) ρ s) =
      ∑ r : Fin ℓ → Fin q,(P s - ∑ a,P (transcriptFiber f s r a)) := by
    apply Finset.sum_congr rfl
    intro r _
    simp only [conditional_drop,fibers,P]
  rw [total,Finset.sum_sub_distrib,sub_div, ← freshRow_transcripts]
  simpa [hq.ne',Fintype.card_fun,P,C] using! telescope ℓ

/-- Information about the deterministic transcript is bounded by information
about its underlying word. The difference is the conditional Holevo
information remaining inside the answer fibers. -/
theorem transcript_information (f : Fin q → X → Y) (hq : 0 < q) (ρ : X → DensityMatrix d)
    [Fintype X] [DecidableEq X] (s : Finset X) (ℓ : ℕ) :
    s.card * ((∑ r : Fin ℓ → Fin q, shannon (prob (fun _ => 1) s (fun x j => f (r j) x)))/(q:ℝ)^ℓ)
    - ((∑ r : Fin ℓ → Fin q, rowConditional (fun x j => f (r j) x) ρ s)/(q:ℝ)^ℓ)
      ≤ fiberInformation ρ s := by
  let g (r : Fin ℓ → Fin q) (x : X) (j : Fin ℓ) := f (r j) x
  have access (r : Fin ℓ → Fin q) :
      s.card * shannon (prob (fun _ => 1) s (g r)) - rowConditional (g r) ρ s ≤ fiberInformation ρ s := by
    rw [rowConditional_eq]
    linarith only [Finset.sum_nonneg (s:=univ) (fun a _ => fiberInformation_nonneg ρ (cell s (g r) a))]
  have total := Finset.sum_le_sum (s:=univ) (fun r _ => access r)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at total
  change s.card * ((∑ r, shannon (prob (fun _ => 1) s (g r)))/(q:ℝ)^ℓ)
    - (∑ r,rowConditional (g r) ρ s)/(q:ℝ)^ℓ ≤ _
  rw [← mul_div_assoc,← sub_div]
  exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hq : (0:ℝ)<q) _)).mpr
    (by simpa [mul_comm] using! total)

end Nonadditivity.SMUniformRows

end
end

section

/- CapacityGap.SMWeightedBlock -/
noncomputable section
namespace Nonadditivity.SMRows
open Entropy Finset TreeBudget PosteriorEntropy
open scoped Classical MatrixOrder ComplexOrder

variable {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]

omit [DecidableEq X] in
/-- The cq chain rule, with a cost attached to each word of each block. -/
theorem weighted_prefix_information {n : ℕ} (V : Fin n → Type*) [∀ j,Fintype (V j)]
    [∀ j,DecidableEq (V j)] (f : ∀ j, X → V j)
    (inj : ∀ x y,(∀ j,f j x=f j y) → x=y)
    (w : X → ℝ) (hw : ∀ x,0≤w x) (hs : ∑ x,w x=1) (ρ : X → DensityMatrix d)
    (cost : Fin n → X → ℝ)
    (localBound : ∀ j s, 0 < mass w s →
      mass w s * (0.424 * shannon (prob w s (f j)) -
        ((posterior w hw ρ s).vonNeumann -
          ∑ y, prob w s (f j) y * (posterior w hw ρ (cell s (f j) y)).vonNeumann))
        ≤ ∑ x ∈ s,w x * cost j x) :
    0.424 * shannon w - (∑ x,w x * ∑ j,cost j x) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x,w x*(ρ x).vonNeumann := by
  let D (s : Finset X) := score w hw ρ s + (1/3 - 0.424) * weightedEntropy w s
  have zero (s : Finset X) (h : mass w s = 0) : D s = 0 := by
    have hz (x) (hx : x ∈ s) : w x = 0 := le_antisymm
      (h ▸ (single_le_sum (f := w) (fun y _ => hw y) hx : w x ≤ mass w s)) (hw x)
    have wz : weightedEntropy w s = 0 := by
      simp only [weightedEntropy, h, zero_mul]
      rw [sum_eq_zero (fun x hx => by rw [hz x hx, zero_mul]),sub_self]
    simp [D,TreeNodes.zero_score w hw ρ s h,wz]
  have leaf (s : Finset X) (h : s.card ≤ 1) : 0 ≤ D s := by
    rcases s.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · exact (zero s (by simp [he,mass])).ge
    · have single : s = {x} := Finset.Subset.antisymm
          (fun y hy => mem_singleton.mpr ((card_le_one.mp h) y hy x hx)) (singleton_subset_iff.mpr hx)
      simp [single,D,TreeNodes.singleton_score,weightedEntropy,mass]
  have node (j : Fin n) (s : Finset X) :
      (∑ y,D (cell s (f j) y)) - (∑ x ∈ s,w x*cost j x) ≤ D s := by
    by_cases h : 0 < mass w s
    · have chain := score_chain w hw ρ s (f j) h
      have entropy := entropy_chain w s (f j) h
      have info := localBound j s h
      simp only [D,sum_add_distrib,← mul_sum]
      nlinarith only [chain,info,entropy]
    · have z : mass w s = 0 := le_antisymm (le_of_not_gt h) (sum_nonneg fun x _ => hw x)
      have cz (y : V j) : mass w (cell s (f j) y) = 0 :=
        le_antisymm (z ▸ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hw x) :
          mass w (cell s (f j) y) ≤ mass w s)) (sum_nonneg fun x _ => hw x)
      have wz (x) (hx : x ∈ s) : w x = 0 := le_antisymm
        (z ▸ (single_le_sum (f := w) (fun y _ => hw y) hx : w x ≤ mass w s)) (hw x)
      have free : (∑ x ∈ s,w x*cost j x) = 0 := sum_eq_zero fun x hx => by rw [wz x hx,zero_mul]
      simp only [zero _ z,fun y => zero _ (cz y),sum_const_zero,free,sub_zero,le_refl]
  have total := BlockRecovery.sum_questions D leaf n V f (fun j x => w x*cost j x) node
    univ (fun x _ y _ => inj x y)
  have norm : mass w univ = 1 := hs
  have wentropy : weightedEntropy w univ = shannon w := by simp [weightedEntropy,norm,shannon]
  simp only [D,score,norm,one_mul,posterior_univ w hw ρ hs,wentropy,← mul_sum] at total
  linarith only [total]

end Nonadditivity.SMRows

namespace Nonadditivity.SMRows
open Entropy Finset TreeBudget PosteriorEntropy
open scoped Classical MatrixOrder ComplexOrder

/-- Expected word information after applying the one-block row lemma on each
positive-mass prefix. Exceptional blocks cost their entire classical entropy. -/
theorem weighted_block_of_word {p m n B : ℕ} [Fact p.Prime] {t : ℝ}
    {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]
    (answerCost : ℝ) (hcost : 0≤answerCost) (hB : 0 < B) (b q : Fin n → ℕ) (reg : Finset (Fin n)) (hq : ∀ j ∈ reg, 0 < q j)
    (hb : ∀ j,b j ≤ m) (ratio : ∀ j ∈ reg,(b j : ℝ) ≤ 1.07*t*q j) (ht : 0 ≤ t)
    (w : X → ℝ) (hw : ∀ x,0≤w x) (hs : ∑ x,w x=1) (ρ : X → DensityMatrix d)
    (f : ∀ j, X → Fin (b j) → ZMod p) (inj : ∀ x y,(∀ j,f j x=f j y) → x=y)
    (g : ∀ j, Fin (q j) → (Fin (b j) → ZMod p) → ZMod p)
    (E : ∀ j, Fin (q j) → ZMod p → Matrix d d ℂ)
    (h₁ : ∀ j i y, E j i y ≤ 1)
    (singleBlock : ∀ j ∈ reg, ∀ (v : (Fin (b j) → ZMod p) → ℝ)
      (hv : ∀ x,0≤v x) (sumv : ∑ x,v x=1) (σ : (Fin (b j) → ZMod p) → DensityMatrix d),
      0.424*(shannon v - Real.log (1+(b j:ℝ)*Real.log p) - Real.log (B:ℝ) - Real.log p)
        - ((b j:ℝ)*answerCost/q j)*(∑ i, ∑ x,v x*(1-( (σ x).matrix * E j i (g j i x)).trace.re)) ≤
      (DensityMatrix.mixture v hv sumv σ).vonNeumann - ∑ x,v x*(σ x).vonNeumann) :
    0.424 * shannon w -
        ((n:ℝ)*(0.424*(Real.log (1+(m:ℝ)*Real.log p)+Real.log (B:ℝ)+Real.log p))
          + (regᶜ.card:ℝ)*(0.424*m*Real.log p)) -
        1.07*t*answerCost*(∑ j, ∑ i, ∑ x,w x*(1-((ρ x).matrix*E j i (g j i (f j x))).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x,w x*(ρ x).vonNeumann := by
  let L := Real.log (p:ℝ)
  let A := 0.424*(Real.log (1+(m:ℝ)*L)+Real.log (B:ℝ)+L)
  let e (j : Fin n) (i : Fin (q j)) (x : X) := 1-((ρ x).matrix*E j i (g j i (f j x))).trace.re
  let cost (j : Fin n) (x : X) := A + (if j∈reg then 0 else 0.424*m*L) + (1.07*t*answerCost)*∑ i,e j i x
  have Lpos : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have Ap : 0 ≤ A := by
    have a : 0 ≤ Real.log (1+(m:ℝ)*L)  := Real.log_nonneg (by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) Lpos])
    have b' : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg (by
      have pos : (1:ℝ) ≤ B := by exact_mod_cast hB
      linarith)
    dsimp [A]; positivity
  have ep (j i x) : 0 ≤ e j i x := by
    have z := Affinity.trace_mono _ (ρ x).positive (h₁ j i (g j i (f j x)))
    simpa [e, (ρ x).normalized] using! sub_nonneg.mpr z
  have localBound (j : Fin n) (s : Finset X) (positive : 0 < mass w s) := by
    let v := prob w s (f j)
    let σ (y) := posterior w hw ρ (cell s (f j) y)
    have hsum := prob_sum w s (f j) positive
    have hpos := prob_pos w hw s (f j)
    have avg := average_children w hw ρ s (f j) positive
    have C : (∑ x ∈ s,w x * cost j x) =
        mass w s * (A+(if j∈reg then 0 else 0.424*m*L)) +
        (1.07*t*answerCost) * ∑ i, ∑ x ∈ s,w x * e j i x := by
      simp only [cost,mul_add,sum_add_distrib,← sum_mul,mass]
      congr 1
      rw [sum_comm (s:=univ) (t:=s)]
      simp only [mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro i _
      ring
    have charge := mul_nonneg (show 0≤1.07*t*answerCost by positivity)
      (sum_nonneg (s:=univ) (fun i _ => sum_nonneg (s:=s) fun x _ => mul_nonneg (hw x) (ep j i x)))
    by_cases hj : j∈reg
    · have info := singleBlock j hj v hpos hsum σ
      change (DensityMatrix.mixture v hpos hsum σ) = posterior w hw ρ s at avg
      rw [avg] at info
      have scale := mul_le_mul_of_nonneg_left info positive.le
      let err := ∑ i, ∑ x ∈ s,w x*e j i x
      have errpos : 0≤err := sum_nonneg fun i _ => sum_nonneg fun x _ => mul_nonneg (hw x) (ep j i x)
      have book : mass w s * (∑ i,∑ y,v y*(1-((σ y).matrix*E j i (g j i y)).trace.re)) = err := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => BlockRecovery.posterior_test_error w hw ρ s (f j) (g j i) (E j i) positive
      have coef : (b j : ℝ)*answerCost/q j ≤ 1.07*t*answerCost := (div_le_iff₀ (Nat.cast_pos.mpr (hq j hj))).mpr (by
        have z := mul_le_mul_of_nonneg_right (ratio j hj) hcost
        linarith only [z])
      have logBound : Real.log (1+(b j:ℝ)*L) ≤ Real.log (1+(m:ℝ)*L) := by
        apply Real.log_le_log (by positivity)
        gcongr
        exact hb j
      have extra := mul_le_mul_of_nonneg_left logBound positive.le
      have errCost := mul_le_mul_of_nonneg_right coef errpos
      have final : mass w s*(0.424*shannon v -
          ((posterior w hw ρ s).vonNeumann - ∑ y,v y*(σ y).vonNeumann)) ≤ ∑ x ∈ s,w x*cost j x := by
        rw [C,if_pos hj,add_zero]
        change _ ≤ mass w s*A + (1.07*t*answerCost)*err
        change mass w s*(0.424*(shannon v - Real.log (1+(b j:ℝ)*L) - Real.log (B:ℝ) - L) -
          ((b j:ℝ)*answerCost/q j)*(∑ i, ∑ y,v y*(1-((σ y).matrix*E j i (g j i y)).trace.re))) ≤ _ at scale
        rw [mul_sub, mul_left_comm (mass w s) ((b j:ℝ)*answerCost/q j),book] at scale
        dsimp only [A]
        linarith only [scale,extra,errCost]
      exact final
    · have cardinal : Real.log (Fintype.card (Fin (b j) → ZMod p)) ≤ (m:ℝ)*L := by
        simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Real.log_pow]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb j) Lpos
      have ent := (shannon_le_log_card v hpos hsum).trans cardinal
      have conc := EntropyMixtures.densityMatrix_mixture_entropy_concave v hpos hsum σ
      change DensityMatrix.mixture v hpos hsum σ = posterior w hw ρ s at avg
      rw [avg] at conc
      have final : mass w s*(0.424*shannon v -
          ((posterior w hw ρ s).vonNeumann - ∑ y,v y*(σ y).vonNeumann)) ≤ ∑ x ∈ s,w x*cost j x := by
        rw [C,if_neg hj]
        linarith only [mul_le_mul_of_nonneg_left ent positive.le,
          mul_le_mul_of_nonneg_left conc positive.le,mul_nonneg positive.le Ap,charge]
      exact final
  have full := weighted_prefix_information (fun j => Fin (b j) → ZMod p) f inj w hw hs ρ cost localBound
  have counts : (∑ j : Fin n, if j∈reg then (0:ℝ) else 0.424*m*L) = (regᶜ.card:ℝ)*(0.424*m*L) := by
    calc
      _ = ∑ j : Fin n, if j∈regᶜ then 0.424*m*L else 0 := by simp only [mem_compl,ite_not]
      _ = _ := by
        rw [← sum_filter, show univ.filter (fun j => j∈regᶜ) = regᶜ from by ext; simp]
        simp
  have totalCost : (∑ x,w x*∑ j,cost j x) =
      (n:ℝ)*A+(regᶜ.card:ℝ)*(0.424*m*L)+(1.07*t*answerCost)*(∑ j,∑ i,∑ x,w x*e j i x) := by
    simp only [cost,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,counts,
      mul_add,← sum_mul,hs,one_mul]
    congr 1
    simp only [mul_sum]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun x j => ∑ i,w x*(1.07*t*answerCost*e j i x))]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    ring
  rw [totalCost] at full
  change 0.424*shannon w - ((n:ℝ)*A+(regᶜ.card:ℝ)*(0.424*m*L)) -
    1.07*t*answerCost*(∑ j,∑ i,∑ x,w x*e j i x) ≤ _
  linarith only [full]

end Nonadditivity.SMRows

end
end

section

/- CapacityGap.SMWeightedFiber -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy PosteriorEntropy
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] {q p B : ℕ}

/-- Except for at most B words, the sum of the row surprisals exceeds
q times the threshold. Summing over the fiber gives its mean row entropy. -/
theorem weighted_fiber_entropy (big : 336 ≤ Real.log p) (hp : 0 < p)
    (f : Fin q → X → Y) (recovers : NonadditiveList.WeightedRecovers f p B) (u : Finset X) :
    (0.93*Real.log p-Real.log 2) * q * ((u.card:ℝ)-B) ≤
      (u.card:ℝ) * ∑ i, shannon (prob (fun _ => 1) u (f i)) := by
  classical
  let C := 0.93*Real.log p-Real.log 2
  have cpos : 0 ≤ C := by dsimp [C]; linarith only [big,Real.log_two_lt_d9]
  rcases u.eq_empty_or_nonempty with rfl | hu
  · simp only [card_empty,Nat.cast_zero,zero_sub,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg cpos (Nat.cast_nonneg q)) (neg_nonpos.mpr (Nat.cast_nonneg B))
  let w := fun _ : X => (1:ℝ)
  let ν (i : Fin q) := prob w u (f i)
  have mass (s : Finset X) : TreeBudget.mass w s = s.card := by simp [w,TreeBudget.mass]
  have pos : 0 < TreeBudget.mass w u := by rw [mass]; exact_mod_cast hu.card_pos
  have νpos (i : Fin q) (y : Y) : 0 ≤ ν i y := prob_pos w (fun _ => zero_le_one) u (f i) y
  have total (i : Fin q) : ∑ y,ν i y = 1 := prob_sum w u (f i) pos
  have atword (x : X) (hx : x∈u) (i : Fin q) : 0 < ν i (f i x) := by
    apply div_pos _ pos
    rw [mass]
    exact_mod_cast card_pos.mpr (show (cell u (f i) (f i x)).Nonempty from ⟨x,by simp [cell,hx]⟩)
  let surprise (x : X) (i : Fin q) := -Real.log (ν i (f i x))
  have nonneg (x : X) (i : Fin q) : 0 ≤ surprise x i := by
    apply neg_nonneg.mpr (Real.log_nonpos (νpos _ _) _)
    rw [← total i]; exact single_le_sum (fun y _ => νpos i y) (mem_univ _)
  let likelihood (x : X) := ∏ i,ν i (f i x)
  let threshold := (2*(p:ℝ)^(-0.93:ℝ))^q
  let good := u.filter (fun x => ¬threshold ≤ likelihood x)
  have survivors : (u.card:ℝ) - B ≤ good.card := by
    have bad := (Finset.card_le_card (show u.filter (fun x => threshold ≤ likelihood x) ⊆
        univ.filter (fun x => threshold ≤ likelihood x) from fun x hx =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)).trans (recovers ν νpos total)
    have both := card_filter_add_card_filter_not (s:=u) (p:=fun x => threshold ≤ likelihood x)
    change _ + good.card = u.card at both
    exact_mod_cast (show (u.card:ℤ) - B ≤ good.card by omega)
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have outside (x : X) (hx : x∈good) : C*q ≤ ∑ i,surprise x i := by
    obtain ⟨inx,small⟩ := mem_filter.mp hx
    have posProd := Finset.prod_pos (s:=univ) (fun i _ => atword x inx i)
    have logs := (Real.log_lt_log posProd (lt_of_not_ge small)).le
    change Real.log (∏ i,ν i (f i x)) ≤ Real.log ((2*(p:ℝ)^(-0.93:ℝ))^q) at logs
    rw [Real.log_prod (fun i _ => (atword x inx i).ne'),Real.log_pow,
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos pp _).ne',Real.log_rpow pp] at logs
    simp only [surprise,Finset.sum_neg_distrib,C]
    linarith only [logs]
  have row (i : Fin q) : (u.card:ℝ)*shannon (ν i) = ∑ x ∈ u,surprise x i := by
    rw [← cell_sum u (f i) (fun x => surprise x i)]
    simp only [shannon,mul_neg,mul_sum,← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro y _
    have remass := weighted_probability w u (f i) pos y
    rw [mass,mass] at remass
    change (u.card:ℝ)*ν i y = _ at remass
    calc
      _ = ((cell u (f i) y).card:ℝ)*(-Real.log (ν i y)) := by rw [← remass]; ring
      _ = _ := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl (fun x hx => by change _ = -Real.log (ν i (f i x)); rw [(mem_filter.mp hx).2])
  have all := Finset.sum_le_sum (s:=good) (fun x hx => outside x hx)
  simp only [sum_const,nsmul_eq_mul] at all
  have extend := Finset.sum_le_sum_of_subset_of_nonneg (s:=good) (t:=u) (f:=fun x => ∑ i, surprise x i) (filter_subset _ _)
    (fun x _ _ => Finset.sum_nonneg (fun i _ => nonneg x i))
  change C*q*((u.card:ℝ)-B) ≤ (u.card:ℝ)*∑ i, shannon (ν i)
  rw [Finset.mul_sum]; simp_rw [row]
  rw [Finset.sum_comm]
  linarith only [all,extend,mul_le_mul_of_nonneg_left survivors (mul_nonneg cpos (Nat.cast_nonneg q))]

end Nonadditivity.SMUniformRows

end
end

section

/- CapacityGap.SMWeightedMixture -/
noncomputable section
namespace Nonadditivity.SMRows
open Entropy Finset
open scoped Classical BigOperators
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
/-- SM, row-query lemma, Step 3. Any bound for uniform subsets, with a cost
linear in the word law, extends to arbitrary words with harmonic overhead.
The information on the right is the ordinary Holevo information in nats. -/
theorem weighted_lift_uniform {d : Type*} [Fintype d] [DecidableEq d]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : X → DensityMatrix d) (cost : X → ℝ) (C : ℝ)
    (uniform : ∀ (S : Finset X) (hS : S.Nonempty),
      (0.424:ℝ) * (Real.log S.card - C) - ∑ x, Bell.uniformOn S x * cost x ≤
        (DensityMatrix.mixture (Bell.uniformOn S) (uniformOn_nonneg S)
          (Bell.uniform_sums_one S hS) ρ).vonNeumann -
          ∑ x, Bell.uniformOn S x * (ρ x).vonNeumann) :
    (0.424:ℝ) * (shannon w - Real.log (1 + Real.log (Fintype.card X)) - C) -
      ∑ x, w x * cost x ≤
        (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by
  classical
  obtain ⟨S,t,nonemptyS,nonneg,total,mix,overhead⟩ := prefix_mixture w hw hs
  let U j := Bell.uniformOn (S j)
  let σ j := DensityMatrix.mixture (U j) (uniformOn_nonneg _) (Bell.uniform_sums_one _ (nonemptyS j)) ρ
  have avg (f : X → ℝ) : (∑ j, t j * ∑ x, U j x * f x) = ∑ x, w x * f x := by
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_mul, mix x]
  have matrix_eq : (DensityMatrix.mixture w hw hs ρ).matrix = ∑ j, (t j : ℂ) • (σ j).matrix := by
    simp only [σ, DensityMatrix.mixture_matrix, Finset.smul_sum, smul_smul]
    rw [sum_comm (s := univ) (t := univ) (f := fun j x => ((t j : ℂ) * (U j x : ℂ)) • (ρ x).matrix)]
    apply sum_congr rfl
    intro x _
    rw [← sum_smul, mix x, Complex.ofReal_sum]
    simp [U]
  have conc := EntropyMixtures.densityMatrix_entropy_concave _ σ t nonneg total matrix_eq
  have component (j) := mul_le_mul_of_nonneg_left (uniform (S j) (nonemptyS j)) (nonneg j)
  have combined : (∑ j, t j * ((0.424:ℝ) * (Real.log (S j).card - C) -
      ∑ x, U j x * cost x)) ≤ ∑ j, t j * ((σ j).vonNeumann - ∑ x, U j x * (ρ x).vonNeumann) :=
    sum_le_sum fun j _ => component j
  have main_term : (∑ j, t j * ((0.424:ℝ) * (Real.log (S j).card - C))) =
      (0.424:ℝ) * ((∑ j, t j * Real.log (S j).card) - C) := by
    calc
      _ = ∑ j, (0.424:ℝ) * (t j * Real.log (S j).card - t j * C) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← mul_sum, sum_sub_distrib, ← sum_mul, total, one_mul]
  simp only [mul_sub (t _) (_ * _) (∑ _, _), mul_sub (t _) (σ _).vonNeumann (∑ _, _),
    sum_sub_distrib, main_term, avg] at combined
  linarith

/-- The harmonic loss and the row-error sum written with the alphabet and
normalization of the row-query lemma. Here `reject i x` is the rejection
probability of the true answer in word state `ρ x`. -/
theorem weighted_word_uniform {p b q B : ℕ} [NeZero p]
    {d : Type*} [Fintype d] [DecidableEq d]
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d) (answerCost : ℝ) (reject : Fin q → (Fin b → ZMod p) → ℝ)
    (uniform : ∀ (S : Finset (Fin b → ZMod p)) (hS : S.Nonempty),
      (0.424:ℝ) * (Real.log S.card - Real.log (B:ℝ) - Real.log p) -
        ((b:ℝ)*answerCost/q) * (∑ x, Bell.uniformOn S x * ∑ i, reject i x) ≤
      (DensityMatrix.mixture (Bell.uniformOn S) (uniformOn_nonneg S)
        (Bell.uniform_sums_one S hS) ρ).vonNeumann -
        ∑ x, Bell.uniformOn S x * (ρ x).vonNeumann) :
    (0.424:ℝ) * (shannon w - Real.log (1 + b * Real.log p) -
      Real.log (B:ℝ) - Real.log p) -
        ((b:ℝ)*answerCost/q) * (∑ i, ∑ x, w x * reject i x) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by
  classical
  let k := (b:ℝ)*answerCost/q
  have gather (u : (Fin b → ZMod p) → ℝ) :
      (∑ x, u x * (k * ∑ i, reject i x)) = k * (∑ x, u x * ∑ i, reject i x) := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  have lifted := weighted_lift_uniform w hw hs ρ (fun x => k * ∑ i, reject i x)
    (Real.log (B:ℝ) + Real.log p) (fun S hS => by
      rw [gather, ← sub_sub]
      exact uniform S hS)
  have alphabet : Real.log (Fintype.card (Fin b → ZMod p)) = b * Real.log p := by
    simp [ZMod.card, Real.log_pow]
  rw [gather, alphabet, ← sub_sub] at lifted
  rw [sum_comm (s := univ) (t := univ) (f := fun i x => w x * reject i x)]
  simpa only [k, Finset.mul_sum] using! lifted

end Nonadditivity.SMRows

end
end

section

/- CapacityGap.SMWeightedTest -/
noncomputable section
namespace Nonadditivity.WeightedNode
open Entropy Channels Affinity
open scoped Matrix MatrixOrder ComplexOrder
variable {d Y : Type*} [Fintype d] [DecidableEq d] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

omit [Fintype d] [DecidableEq d] [AddCommGroup Y] in
private theorem entry (M : Y → Mat d) (u v : Y) (i j : d) :
    QIT.Classical.blockDiagonal M (u,i) (v,j) = if u=v then M u i j else 0 := by
  change QIT.Classical.block (QIT.Classical.blockDiagonal M) u v i j = _
  by_cases h : u = v
  · subst v; simp
  · simp [h]

private def cq (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1) (s : Y → DensityMatrix d) :
    DensityMatrix (Y × d) where
  matrix := QIT.Classical.blockDiagonal (fun y => (w y : ℂ) • (s y).matrix)
  positive := QIT.Classical.blockDiagonal_posSemidef _ (fun y => (s y).positive.smul (by exact_mod_cast hw y))
  normalized := by
    rw [QIT.Classical.blockDiagonal_trace]
    simp only [Matrix.trace_smul, DensityMatrix.normalized, smul_eq_mul, mul_one]
    exact_mod_cast hs

omit [AddCommGroup Y] in
private theorem cq_entropy (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1) (s : Y → DensityMatrix d) :
    (cq w hw hs s).vonNeumann = shannon w + ∑ y, w y * (s y).vonNeumann := by
  apply FlagEntropy.entropy_of_flags w hw hs s _
  · intro f i j
    simp [cq, entry, Matrix.smul_apply]
  · intro f g h i j
    simp [cq, entry, h]

private def rotate (k : Y) : Equiv.Perm (Y × d) := Equiv.prodCongr (Equiv.addRight k) (Equiv.refl d)

private def shift (k : Y) : unitary (Mat (Y×d)) :=
  ⟨(rotate k).permMatrix ℂ, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

private theorem shift_apply (k : Y) (X : Mat (Y×d)) (u v : Y) (i j : d) :
    Collision.translate shift k X (u,i) (v,j) = X (u+k,i) (v+k,j) := by
  simp only [Collision.translate, shift, Matrix.conjTranspose_permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply,
    Equiv.Perm.inv_def, Equiv.symm_symm, id_eq]
  rfl

omit [DecidableEq Y] in
private theorem uniform_sum : (∑ _ : Y, (Fintype.card Y : ℝ)⁻¹) = 1 := by
  simp [Fintype.card_ne_zero]

private theorem uniform_twirl (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y=1) (s : Y → DensityMatrix d) :
    let β := DensityMatrix.mixture w hw hs s
    let a := cq w hw hs s
    let b := cq (fun _ : Y => (Fintype.card Y : ℝ)⁻¹) (fun _ => by positivity) uniform_sum (fun _ => β)
    (KrausChannel.uniformUnitary (shift (d:=d) (Y:=Y))).map a.matrix = b.matrix ∧
      ∀ k, Collision.translate (shift (d:=d)) k b.matrix = b.matrix := by
  dsimp only
  let N : ℝ := Fintype.card Y
  let a := cq w hw hs s
  let β := DensityMatrix.mixture w hw hs s
  have hβ (i j : d) : β.matrix i j = ∑ y, (w y : ℂ)*(s y).matrix i j := by
    simp [β, DensityMatrix.mixture, Matrix.sum_apply, Matrix.smul_apply]
  constructor
  · ext ⟨u,i⟩ ⟨v,j⟩ : 1
    simp only [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    change (∑ k, ((1/N:ℝ):ℂ) * Collision.translate (shift (d:=d)) k a.matrix (u,i) (v,j)) = _
    simp only [shift_apply, a, cq, entry, add_right_cancel_iff, Matrix.smul_apply, smul_eq_mul]
    by_cases h : u=v
    · simp only [h, if_true, ← Finset.mul_sum, one_div]
      change ((N⁻¹:ℝ):ℂ) * (∑ y, (w (v+y) : ℂ)*(s (v+y)).matrix i j) = ((N⁻¹:ℝ):ℂ) * β.matrix i j
      congr 1
      exact (Equiv.sum_comp (Equiv.addLeft v) (fun y => (w y : ℂ)*(s y).matrix i j)).trans (hβ i j).symm
    · simp [h]
  · intro k
    ext ⟨u,i⟩ ⟨v,j⟩ : 1
    simp [shift_apply, cq, entry]

omit [AddCommGroup Y] in
private theorem block_test (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y=1)
    (s : Y → DensityMatrix d) (E : Y → Mat d) :
    ((cq w hw hs s).matrix * QIT.Classical.blockDiagonal E).trace.re =
      ∑ y, w y * ((s y).matrix * E y).trace.re := by
  change (QIT.Classical.blockDiagonal _ * QIT.Classical.blockDiagonal E).trace.re = _
  rw [QIT.Classical.blockDiagonal_mul, QIT.Classical.blockDiagonal_trace, Complex.re_sum]
  simp [Matrix.trace_smul]

omit [AddCommGroup Y] in
private theorem controlled_effect (E : Y → Mat d) (h₀ : ∀ y, 0 ≤ E y) (h₁ : ∀ y, E y ≤ 1) :
    0 ≤ QIT.Classical.blockDiagonal E ∧ QIT.Classical.blockDiagonal E ≤ 1 := by
  refine ⟨(QIT.Classical.blockDiagonal_posSemidef _ (fun y => Matrix.nonneg_iff_posSemidef.mp (h₀ y))).nonneg, ?_⟩
  have h := QIT.Classical.blockDiagonal_posSemidef (fun y => 1-E y) (fun y => Matrix.le_iff.mp (h₁ y))
  rw [QIT.Classical.blockDiagonal_sub] at h
  have hone : QIT.Classical.blockDiagonal (fun _ : Y => (1 : Mat d)) = 1 := by
    ext ⟨u,i⟩ ⟨v,j⟩ : 1
    by_cases h : u=v <;> simp [entry, Matrix.one_apply, h]
  rw [hone] at h
  exact h

/-- One parity node of the recovery tree. Different label-conditioned effects
are allowed, and their sum is bounded on every memory state. -/
theorem one_node (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y=1)
    (s : Y → DensityMatrix d) (E : Y → Mat d) (h₀ : ∀ y, 0 ≤ E y) (h₁ : ∀ y, E y ≤ 1)
    (cap : ℝ) (hc : 1 ≤ cap) (hpack : ∑ y, E y ≤ cap • (1 : Mat d)) :
    let β := DensityMatrix.mixture w hw hs s
    let χ := β.vonNeumann - ∑ y, w y * (s y).vonNeumann
    let err := ∑ y, w y * (1 - ((s y).matrix*E y).trace.re)
    shannon w - χ ≤ Real.log cap + err * (Real.log (Fintype.card Y)-Real.log cap) + Real.log 2 := by
  let β := DensityMatrix.mixture w hw hs s
  let N : ℝ := Fintype.card Y
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let a := cq w hw hs s
  let b := cq (fun _ : Y => N⁻¹) (fun _ => inv_nonneg.mpr hN.le) uniform_sum (fun _ => β)
  let P := QIT.Classical.blockDiagonal E
  obtain ⟨havg,hfix⟩ := uniform_twirl w hw hs s
  have hid : (shift (0 : Y) : unitary (Mat (Y×d))) = 1 := by
    apply Subtype.ext
    have hz : (rotate (d:=d) (0:Y)) = 1 := by ext x <;> simp [rotate]
    simp [shift, hz]
  have hd : a.matrix ≤ N • b.matrix := by
    apply le_card_smul_twirl a b shift 0 hid
    rw [← havg]
    simp only [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ext i j : 1
    simp [a, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  have hD : relativeEntropy a b = b.vonNeumann - a.vonNeumann :=
    MaskIncrement.entropy_of_erase _ _ _ havg hfix
  have hp := controlled_effect E h₀ h₁
  have hq : (b.matrix*P).trace.re ≤ cap/N := by
    rw [show (b.matrix*P).trace.re = _ from block_test _ _ _ _ E, ← Finset.mul_sum,
      ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    have hm := trace_mono _ β.positive hpack
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, β.normalized] at hm
    simpa [inv_mul_eq_div, Complex.real_smul] using!
      mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hN.le)
  have h := BinaryDPI.binary_test a b hd P hp.1 hp.2 hq
  have hba := cq_entropy (fun _ : Y => N⁻¹) (fun _ => inv_nonneg.mpr hN.le) uniform_sum (fun _ => β)
  have hu : shannon (fun _ : Y => N⁻¹) = Real.log N := by
    rw [shannon, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change -(N*(N⁻¹ * Real.log N⁻¹)) = Real.log N
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul, Real.log_inv, neg_neg]
  have hS : b.vonNeumann = Real.log N + β.vonNeumann := by
    rw [hba, hu, ← Finset.sum_mul, uniform_sum, one_mul]
  have hA : a.vonNeumann = _ := cq_entropy w hw hs s
  have htrue := block_test w hw hs s E
  change (a.matrix*P).trace.re = _ at htrue
  rw [hD, hS, hA, Real.log_div (zero_lt_one.trans_le hc).ne' hN.ne'] at h
  dsimp only
  rw [show (∑ y, w y*(1-((s y).matrix*E y).trace.re)) = 1-(a.matrix*P).trace.re by
    simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, hs, htrue]]
  change _ ≤ Real.log cap + _ * (Real.log N-Real.log cap) + _
  nlinarith only [h]

end Nonadditivity.WeightedNode

end
end

section

/- CapacityGap.SMWeightedTestFiber -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy Channels PosteriorEntropy
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {X Y d : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] [Fintype d] [DecidableEq d] [Nonempty d]
omit [Fintype X] [DecidableEq X] in
/-- A single row tested on the memory of this posterior fiber. Weighting by
the fiber size gives exactly the sum of the wordwise Born rejection errors. -/
theorem weighted_tested_fiber (ρ : X → DensityMatrix d) (s : Finset X) (f : X → Y)
    (E : Y → Matrix d d ℂ) (lo : ∀ y, 0 ≤ E y) (hi : ∀ y, E y ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (pack : ∑ y, E y ≤ H • (1 : Matrix d d ℂ)) :
    (s.card : ℝ) * (shannon (prob (fun _ => 1) s f) - Real.log H - Real.log 2)
      - (Real.log (Fintype.card Y)-Real.log H) * (∑ x ∈ s, (1-((ρ x).matrix*E (f x)).trace.re))
      ≤ fiberInformation ρ s - ∑ y, fiberInformation ρ (cell s f y) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [fiberInformation, cell]
  have masspos : 0 < TreeBudget.mass (fun _ => (1 : ℝ)) s := by
    simp only [TreeBudget.mass,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hs.card_pos
  have countMass (u : Finset X) : TreeBudget.mass (fun _ => (1:ℝ)) u = u.card := by simp [TreeBudget.mass]
  have node := WeightedNode.one_node _ (prob_pos _ (fun _ => zero_le_one) s f)
    (prob_sum _ _ _ masspos) (fun y => posterior _ (fun _ => zero_le_one) ρ (cell s f y))
    E lo hi H hH pack
  dsimp only at node
  rw [average_children _ _ _ _ _ masspos] at node
  have scaled := mul_le_mul_of_nonneg_left node masspos.le
  have he := TreeNodes.weighted_error _ (fun _ => zero_le_one) ρ s f E masspos
  have children := show TreeBudget.mass (fun _ => (1 : ℝ)) s *
      (∑ y, prob (fun _ => 1) s f y * (posterior _ (fun _ => zero_le_one) ρ (cell s f y)).vonNeumann)
      = ∑ y, (cell s f y).card * (posterior _ (fun _ => zero_le_one) ρ (cell s f y)).vonNeumann by
    simp only [Finset.mul_sum, ← mul_assoc, weighted_probability _ s f masspos]
    simp only [countMass]
  simp only [countMass, one_mul, Finset.sum_sub_distrib] at he
  simp only [countMass] at children scaled
  simp only [fiberInformation, Finset.sum_sub_distrib, cell_sum]
  linarith only [scaled,children,congrArg (· * (Real.log (Fintype.card Y)-Real.log H)) he]

end Nonadditivity.SMUniformRows

end
end

section

/- CapacityGap.SMWeightedTranscript -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy PosteriorEntropy
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] {q p B : ℕ}

/-- For a uniform word on a nonempty support, the average transcript entropy
over the q^ℓ ordered row tuples is H(Y_R | R). -/
theorem weighted_transcript_entropy (big : 336 ≤ Real.log p) (hp : 1 < p) (hq : 0 < q)
    (cardY : Fintype.card Y = p) (f : Fin q → X → Y) (recovers : NonadditiveList.WeightedRecovers f p B)
    (s : Finset X) (hs : s.Nonempty) (ℓ : ℕ) (depth : ∀ j<ℓ,p^j*B*p ≤ s.card) :
    (0.93*Real.log p-Real.log 2)*(1-1/(p:ℝ))*(ℓ:ℝ) ≤
      (∑ r : Fin ℓ → Fin q,shannon (prob (fun _ : X => (1:ℝ)) s (answers f r))) / (q:ℝ)^ℓ := by
  classical
  let C := 0.93*Real.log p-Real.log 2
  let w := fun _ : X => (1:ℝ)
  let H := weightedEntropy w
  have hw (u : Finset X) : TreeBudget.mass w u = u.card := by simp [TreeBudget.mass,w]
  have cpos : 0 ≤ C := by dsimp [C]; linarith only [big,Real.log_two_lt_d9]
  have qpos : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have ppos : 0 < (p:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hp)
  have one (u : Finset X) :
      (∑ _x ∈ u,(C - (0:ℝ))) - C*(B:ℝ) ≤ H u - freshRow f H u := by
    rcases u.eq_empty_or_nonempty with rfl | hu
    · have z : H ∅ = 0 := by simp [H,weightedEntropy,hw]
      change _ ≤ H ∅ - (∑ i,∑ y,H (cell ∅ (f i) y))/q
      simp only [sum_empty,cell,filter_empty,z,sum_const_zero,zero_div,sub_zero,zero_sub]
      exact neg_nonpos.mpr (by positivity)
    have hu' : 0<TreeBudget.mass w u := by rw [hw]; exact Nat.cast_pos.mpr hu.card_pos
    have book (i : Fin q) : H u - (∑ y,H (cell u (f i) y)) =
        TreeBudget.mass w u * shannon (prob w u (f i)) := entropy_chain w u (f i) hu'
    have chain := Finset.sum_congr (s₁ := univ) rfl fun i _ => book i
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,hw] at chain
    have fibers := weighted_fiber_entropy big (by omega) f recovers u
    change C*q*((u.card:ℝ)-B) ≤ (u.card:ℝ)*∑ i,shannon (prob w u (f i)) at fibers
    change _ ≤ H u - (∑ i,∑ y,H (cell u (f i) y))/q
    apply (mul_le_mul_iff_of_pos_right qpos).mp
    simp only [sub_mul,div_mul_cancel₀ _ qpos.ne']
    simp only [sub_zero,sum_const,nsmul_eq_mul]
    linarith only [chain,fibers]
  have small (j : ℕ) (hj : j < ℓ) :
      (Fintype.card Y:ℝ)^j*(C*B) ≤ (C-C*(1-1/(p:ℝ)))*s.card := by
    have bound : (p:ℝ)^j*B*p ≤ s.card := by exact_mod_cast depth j hj
    have scaled := mul_le_mul_of_nonneg_left bound cpos
    rw [cardY]
    apply (mul_le_mul_iff_of_pos_right ppos).mp
    field_simp
    nlinarith only [scaled]
  have raw := independent_rows_difference f hq H (fun _ => 0) C (C*(B:ℝ)) one s ℓ (C*(1-1/(p:ℝ))) small
  have positive : 0 < TreeBudget.mass w s := by rw [hw]; exact Nat.cast_pos.mpr hs.card_pos
  have transcript (r : Fin ℓ → Fin q) (a : Fin ℓ → Y) :
      cell s (answers f r) a = transcriptFiber f s r a := by
    ext x
    simp [cell,answers,transcriptFiber,funext_iff]
  have chain (r : Fin ℓ → Fin q) : H s - (∑ a,H (cell s (answers f r) a)) =
    TreeBudget.mass w s * shannon (prob w s (answers f r)) := entropy_chain w s (answers f r) positive
  have sumChain := Finset.sum_congr (s₁ := univ) rfl fun r _ => chain r
  simp only [transcript,sum_sub_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,hw,←mul_sum] at sumChain
  rw [freshRow_transcripts] at raw
  simp only [sum_const_zero,sub_zero] at raw
  apply (le_div_iff₀ (pow_pos qpos ℓ)).mpr
  apply (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hs.card_pos : 0<(s.card:ℝ))).mp
  have h := (le_div_iff₀ (pow_pos qpos ℓ)).mp (by rw [neg_div]; linarith only [raw] :
    -(∑ r : Fin ℓ → Fin q, ∑ a : Fin ℓ → Y,H (transcriptFiber f s r a)) / (q:ℝ)^ℓ ≥
    (ℓ:ℝ)*((s.card:ℝ)*(C*(1-1/(p:ℝ)))) - H s)
  dsimp [C] at h
  linarith only [h,sumChain]

end Nonadditivity.SMUniformRows

end
end

section

/- CapacityGap.CatalogueWideRowQuery -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy Channels PosteriorEntropy
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {X Y d : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] [Fintype d] [DecidableEq d] [Nonempty d] {p q B : ℕ}

private theorem wide_row_margin (hp : 1 < p) {H : ℝ} (big : 336 ≤ Real.log p)
    (hH : Real.log H ≤ Real.log p/2) : 0.424*Real.log p + Real.log H + Real.log 2 ≤
    (0.93*Real.log p-Real.log 2)*(1-1/(p:ℝ)) := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have sqrtlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr pp)
  rw [Real.log_sqrt pp.le] at sqrtlog
  have largeRoot : 169 ≤ Real.sqrt p := by linarith only [big,sqrtlog]
  have largeP : 10000 ≤ (p:ℝ) := by
    nlinarith only [largeRoot,mul_self_le_mul_self (by norm_num : (0:ℝ)≤169) largeRoot,Real.sq_sqrt pp.le]
  have recip : 1/(p:ℝ) ≤ 1/10000 := (div_le_iff₀ pp).mpr (by linarith only [largeP])
  have cpos : 0 ≤ 0.93*Real.log p-Real.log 2 := by linarith only [big,Real.log_two_lt_d9]
  have loss := mul_le_mul_of_nonneg_left recip cpos
  linarith only [big,hH,loss,Real.log_two_lt_d9]

/-- The input is uniform on s. The classical lower bound and the conditional
entropy upper bound refer to precisely the same randomly selected row tuple
and the same quantum register. -/
private theorem wide_transcript_gain (hp : 1 < p) (hq : 0 < q)
    (hbig : 336 ≤ Real.log p) (cardY : Fintype.card Y = p)
    (f : Fin q → X → Y) (recovers : NonadditiveList.WeightedRecovers f p B)
    (ρ : X → DensityMatrix d) (E : Fin q → Y → Matrix d d ℂ)
    (lo : ∀ i y, 0 ≤ E i y) (hi : ∀ i y, E i y ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (smallH : Real.log H ≤ Real.log p/2)
    (pack : ∀ i, ∑ y, E i y ≤ H • (1 : Matrix d d ℂ))
    (s : Finset X) (hs : s.Nonempty) (ℓ : ℕ) (depth : ∀ j<ℓ,p^j*B*p ≤ s.card) :
    (ℓ:ℝ)*((s.card:ℝ)*((0.424:ℝ)*Real.log p) -
      ∑ x ∈ s, ((Real.log p - Real.log H) / q)*(∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re)))
      ≤ fiberInformation ρ s := by
  let L := Real.log p
  let V := L - Real.log H
  let e (i : Fin q) (x : X) := 1-((ρ x).matrix * E i (f i x)).trace.re
  let cost (x : X) := (V/q)*(∑ i,e i x)
  let C := (∑ r : Fin ℓ → Fin q, rowConditional (answers f r) ρ s)/(q:ℝ)^ℓ
  let A := (∑ r : Fin ℓ → Fin q, shannon (prob (fun _ => 1) s (answers f r)))/(q:ℝ)^ℓ
  have tested (i : Fin q) : rowConditional (f i) ρ s ≤
      s.card*(Real.log H + Real.log 2) + V*(∑ x ∈ s,e i x) := by
    have hi  := weighted_tested_fiber ρ s (f i) (E i) (lo i) (hi i) H hH (pack i)
    rw [cardY] at hi
    rw [rowConditional_eq]
    dsimp only [V,L,e]
    linarith only [hi]
  have root : (∑ i, rowConditional (f i) ρ s)/(q:ℝ) ≤
      s.card*(Real.log H + Real.log 2) + (∑ x ∈ s,cost x) := by
    have all := Finset.sum_le_sum (s:=univ) (fun i _ => tested i)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at all
    have charge : (q:ℝ)*(∑ x ∈ s,cost x) = V*(∑ i, ∑ x ∈ s,e i x) := by
      dsimp only [cost]
      rw [← Finset.mul_sum,Finset.sum_comm,←mul_assoc]
      field_simp
    apply (div_le_iff₀ (show (0:ℝ)<q by exact_mod_cast hq)).mpr
    linarith only [all,charge]
  have klass : (0.93*L-Real.log 2)*(1-1/(p:ℝ))*(ℓ:ℝ) ≤ A :=
    weighted_transcript_entropy hbig hp hq cardY f recovers s hs ℓ depth
  have condition : C ≤ (ℓ:ℝ)*((∑ i,rowConditional (f i) ρ s)/(q:ℝ)) :=
    transcript_conditional_le f hq ρ s ℓ
  have dpi : s.card*A-C ≤ fiberInformation ρ s := transcript_information f hq ρ s ℓ
  have coef := mul_le_mul_of_nonneg_left (wide_row_margin hp hbig smallH)
    (show 0≤(s.card:ℝ)*(ℓ:ℝ) by positivity)
  change (ℓ:ℝ)*((s.card:ℝ)*((0.424:ℝ)*L) - ∑ x ∈ s,cost x) ≤ _
  change (s.card:ℝ)*ℓ*((0.424:ℝ)*L + Real.log H + Real.log 2) ≤
    (s.card:ℝ)*ℓ*((0.93*L-Real.log 2)*(1-1/(p:ℝ))) at coef
  linarith only [coef,dpi,condition,mul_le_mul_of_nonneg_left klass (Nat.cast_nonneg (α:=ℝ) s.card),
    mul_le_mul_of_nonneg_left root (Nat.cast_nonneg (α:=ℝ) ℓ)]

variable {X Y d : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] [Fintype d] [DecidableEq d] [Nonempty d] {p q B b : ℕ}

/-- Uniform support step in the row-query proof. The quantum system, tests, and set of words are
fixed throughout the independent row draws. Only the uniformity of the word
law on this set is used. -/
private theorem wide_support_information (hp : 1 < p) (hq : 0 < q) (hB : 0 < B)
    (hbig : 336 ≤ Real.log p) (cardY : Fintype.card Y = p) (words : Fintype.card X ≤ p^b)
    (f : Fin q → X → Y) (recovers : NonadditiveList.WeightedRecovers f p B)
    (ρ : X → DensityMatrix d) (E : Fin q → Y → Matrix d d ℂ)
    (lo : ∀ i y, 0 ≤ E i y) (hi : ∀ i y, E i y ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (smallH : Real.log H ≤ Real.log p/2)
    (pack : ∀ i, ∑ y, E i y ≤ H • (1 : Matrix d d ℂ)) (s : Finset X) (hs : s.Nonempty) :
    (0.424:ℝ)*(Real.log s.card - Real.log (B:ℝ) - Real.log p)
       - ((b:ℝ)*(Real.log p-Real.log H)/q) * (∑ x, Bell.uniformOn s x *
         (∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re))) ≤
      (DensityMatrix.mixture (Bell.uniformOn s) (uniform_nonneg s) (Bell.uniform_sums_one s hs) ρ).vonNeumann
        - ∑ x, Bell.uniformOn s x*(ρ x).vonNeumann := by
  let L := Real.log p
  let V := L - Real.log H
  let cost (x : X) := (V/q)*(∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re))
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hp.le)
  have costpos (x : X) : 0 ≤ cost x := by
    apply mul_nonneg (div_nonneg (show 0≤V by dsimp [V]; linarith only [hL,smallH]) (Nat.cast_nonneg _))
    apply Finset.sum_nonneg
    intro i _
    apply sub_nonneg.mpr
    simpa only [Matrix.mul_one, (ρ x).normalized, Complex.one_re] using!
      Affinity.trace_mono _ (ρ x).positive (hi i (f i x))
  obtain ⟨ℓ,hb,rangeLog,depth⟩ := query_depth hp hB hs.card_pos ((Finset.card_le_univ s).trans words)
  have bound := wide_transcript_gain hp hq hbig cardY f recovers ρ E lo hi H hH
    smallH pack s hs ℓ depth
  let χ := (DensityMatrix.mixture (Bell.uniformOn s) (uniform_nonneg s) (Bell.uniform_sums_one s hs) ρ).vonNeumann
        - ∑ x, Bell.uniformOn s x*(ρ x).vonNeumann
  rw [fiberInformation_uniform ρ s hs] at bound
  change (ℓ:ℝ)*((s.card:ℝ)*((0.424:ℝ)*L) - ∑ x ∈ s, cost x) ≤ s.card*χ at bound
  have sc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have charge : (∑ x ∈ s, cost x) = s.card * (∑ x, Bell.uniformOn s x * cost x) := by
    rw [uniform_average,mul_div_cancel₀ _ sc.ne']
  rw [charge] at bound
  have step : (0.424:ℝ)*(ℓ*L) - ℓ*(∑ x, Bell.uniformOn s x * cost x) ≤ χ := by
    apply (mul_le_mul_iff_of_pos_left sc).mp
    linarith only [bound]
  have posmean := Finset.sum_nonneg (s:=univ) (fun x _ => mul_nonneg (uniform_nonneg s x) (costpos x))
  have bcost := mul_le_mul_of_nonneg_right (show (ℓ:ℝ) ≤ b by exact_mod_cast hb) posmean
  have replace : (0.424:ℝ)*(Real.log s.card - Real.log (B:ℝ) - L) -
      b*(∑ x, Bell.uniformOn s x * cost x) ≤ χ := by
    linarith only [rangeLog,step,bcost]
  have mean : (∑ x, Bell.uniformOn s x * cost x) =
      (V/q) * ∑ x, Bell.uniformOn s x * (∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by dsimp [cost]; ring
  rw [mean] at replace
  simpa only [V, L, mul_div_assoc, mul_assoc] using! replace

end Nonadditivity.SMUniformRows

open Finset Nonadditivity Nonadditivity.Entropy
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- SM, information from independent row queries. The alphabet contains all
words of length b. The tests are applied to the word's conditional state and
the entropy on the right is the Holevo information in nats. -/
theorem Nonadditivity.SMRows.wide_word_information
    {p b q B : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (hp : 1 < p) (large : 336 ≤ Real.log p) (hq : 0 < q) (hB : 0 < B)
    (f : Fin q → (Fin b → ZMod p) → ZMod p)
    (lists : NonadditiveList.WeightedRecovers f p B)
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d)
    (E : Fin q → ZMod p → Matrix d d ℂ) (pos : ∀ i s, 0 ≤ E i s)
    (contractive : ∀ i s, E i s ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (small : Real.log H ≤ Real.log p/2)
    (packing : ∀ i, ∑ s, E i s ≤ H • (1 : Matrix d d ℂ)) :
    (0.424 : ℝ) * (shannon w - Real.log (1 + b * Real.log p) -
      Real.log (B : ℝ) - Real.log p) -
        ((b : ℝ)*(Real.log p-Real.log H)/q) * (∑ i, ∑ x, w x * (1-((ρ x).matrix * E i (f i x)).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by
  classical
  refine SMRows.weighted_word_uniform w hw hs ρ (Real.log p-Real.log H)
    (fun i x => 1-((ρ x).matrix * E i (f i x)).trace.re) (fun S hS => ?_)
  have recovered : NonadditiveList.WeightedRecovers f p B := lists
  have alphabet : Fintype.card (ZMod p) = p := ZMod.card p
  have words : Fintype.card (Fin b → ZMod p) ≤ p^b := by simp [ZMod.card]
  exact SMUniformRows.wide_support_information hp hq hB large alphabet words f recovered
    ρ E pos contractive H hH small packing S hS

namespace Nonadditivity.SMRows
open Entropy Finset
open scoped Classical MatrixOrder ComplexOrder

theorem wide_block_information {p m n B : ℕ} [Fact p.Prime] {t : ℝ}
    {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]
    (hL : (336:ℝ) ≤ Real.log p) (hB : 0 < B) (k : ℝ) (hk : 1 ≤ k)
    (hsmall : Real.log k ≤ Real.log p / 2) (b q : Fin n → ℕ) (reg : Finset (Fin n)) (hq : ∀ j ∈ reg, 0 < q j)
    (hb : ∀ j,b j ≤ m) (ratio : ∀ j ∈ reg,(b j : ℝ) ≤ 1.07*t*q j) (ht : 0 ≤ t)
    (w : X → ℝ) (hw : ∀ x,0≤w x) (hs : ∑ x,w x=1) (ρ : X → DensityMatrix d)
    (f : ∀ j, X → Fin (b j) → ZMod p) (inj : ∀ x y,(∀ j,f j x=f j y) → x=y)
    (g : ∀ j, Fin (q j) → (Fin (b j) → ZMod p) → ZMod p)
    (E : ∀ j, Fin (q j) → ZMod p → Matrix d d ℂ)
    (h₀ : ∀ j i y,0 ≤ E j i y) (h₁ : ∀ j i y, E j i y ≤ 1)
    (pack : ∀ j ∈ reg,∀ i, ∑ y,E j i y ≤ k • (1 : Matrix d d ℂ))
    (recover : ∀ j ∈ reg, NonadditiveList.WeightedRecovers (g j) p B) :
    0.424 * shannon w -
        ((n:ℝ)*(0.424*(Real.log (1+(m:ℝ)*Real.log p)+Real.log (B:ℝ)+Real.log p))
          + (regᶜ.card:ℝ)*(0.424*m*Real.log p)) -
        1.07*t*(Real.log p-Real.log k)*(∑ j, ∑ i, ∑ x,w x*(1-((ρ x).matrix*E j i (g j i (f j x))).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x,w x*(ρ x).vonNeumann := by
  apply weighted_block_of_word (Real.log p-Real.log k) (by linarith only [hsmall,hL]) hB b q reg hq hb ratio ht w hw hs ρ f inj g E h₁
  intro j hj v hv sumv σ
  exact wide_word_information (Fact.out : p.Prime).one_lt hL (hq j hj) hB (g j) (recover j hj)
    v hv sumv σ (E j) (h₀ j) (h₁ j) k hk hsmall (pack j hj)

end Nonadditivity.SMRows

end
end

section

/- CapacityGap.WeightedRegularMask -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Finset LocalChart SchurRectangle
open scoped Classical

/-- Blocks with at least 0.47m queried coordinates and at most 0.501tm restored coordinates. -/
def currentRegularBlocks {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
    (t : ℝ) (b c : Fin (n*m) → Bool) : Finset (Fin n) :=
  univ.filter fun j => 0.47*(m:ℝ) ≤ q A b c j ∧
    ((positions (color A b c j) 1).card:ℝ) ≤ 0.501*t*m

end Nonadditivity.DeterministicEntropy.Physical

end
end

section

/- CapacityGap.CatalogueWideRows -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Finset LocalChart RegularMasks IntegratedRecovery SchurRectangle
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {p m n B : ℕ} [Fact p.Prime]

def currentPerBlock (p m B : ℕ) : ℝ :=
  0.424*(Real.log (1+(m:ℝ)*Real.log p)+Real.log (B:ℝ)+Real.log p)

private theorem wide_per_mask (A : Fin n → RecoveryFrame p m) (hm : 0 < m)
    (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L) (hB : 0 < B)
    (lists : ∀ j, NonadditiveList.OnWeightedForm (A j).J B) (R : Assignment A) (packed : R.Packed Q.root)
    (b c : Fin (n*m) → Bool) :
    let t := 15/Real.log (p:ℝ)
    let reg := currentRegularBlocks A t b c
    0.424*Entropy.shannon (R b c).prob -
      (n*currentPerBlock p m B + regᶜ.card*(0.424*m*Real.log p)) -
      1.07*t*Q.theta*(∑ j, ∑ i, (R b c).error j i) ≤ (R b c).information := by
  intro t reg
  let added j := (positions (color A b c j) 1).card
  have hL : 0 < Real.log (p:ℝ) := by rw [← Q.L_eq]; linarith only [big]
  have ht : 0 < t := div_pos (by norm_num) hL
  have shape (j : Fin n) (hj : j ∈ reg) :
      0.47*(m:ℝ) ≤ q A b c j ∧ (added j : ℝ) ≤ 0.501*t*m := (mem_filter.mp hj).2
  have positive (j : Fin n) (hj : j ∈ reg) : 0 < q A b c j := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 0.47*(m:ℝ)) (shape j hj).1)
  have bound (j : Fin n) : added j ≤ m :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  have ratio (j : Fin n) (hj : j∈reg) : (added j : ℝ) ≤ 1.07*t*q A b c j := by
    linarith only [(shape j hj).2, mul_le_mul_of_nonneg_left (shape j hj).1 ht.le]
  have recovers (j : Fin n) (hj : j∈reg) :
      NonadditiveList.WeightedRecovers (fun i x => parity A b c j i x) p B := by
    have cols : (added j:ℝ)*Real.log p ≤ 7.515*m := by
      have bd := mul_le_mul_of_nonneg_right (shape j hj).2 hL.le
      have eq : 0.501*t*m*Real.log p = 7.515*m := by dsimp [t]; field_simp; ring
      rw [eq] at bd
      exact bd
    exact lists j (color A b c j) (shape j hj).1 cols (invertible A b c j)
  have cap : 1 ≤ Q.root := by
    rw [Q.root_eq]
    exact_mod_cast Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  have theta : Q.theta = Real.log p-Real.log Q.root := by
    rw [Q.theta_eq,Real.log_div (by exact_mod_cast (Fact.out : p.Prime).ne_zero) (by linarith only [cap])]
  rw [theta]
  exact SMRows.wide_block_information (Q.L_eq ▸ big) hB Q.root cap (Q.L_eq ▸ Q.log_root)
    added (q A b c) reg positive bound ratio ht.le (R b c).prob (R b c).prob_nonneg
    (R b c).unitMass (R b c).density (coordinate A b c) (separates A b c)
    (fun j i x => parity A b c j i x) (R b c).effect
    (fun j i y => ((packed b c).1 j i y).1) (fun j i y => ((packed b c).1 j i y).2)
    (fun j _ => (packed b c).2 j) recovers

/-- The finite normalized record lower bound. Every block incurs the
logarithmic overhead, while an irregular block can additionally lose its
entire entropy. The error coefficient is 1.07t times the log ratio of the alphabet to the packing bound. -/
theorem wide_record_lower (A : Fin n → RecoveryFrame p m) (hm : 0 < m) (hn : 0 < n)
    (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L) (hB : 0 < B)
    (lists : ∀ j, NonadditiveList.OnWeightedForm (A j).J B) (R : Assignment A) (packed : R.Packed Q.root) :
    let t := 15/Real.log (p:ℝ)
    let frac := joint Q.l t (fun b c : Fin (n*m) → Bool =>
      ((currentRegularBlocks A t b c)ᶜ.card : ℝ))/(n:ℝ)
    0.424*R.wordRate Q.l t -
      (currentPerBlock p m B/m + frac*(0.424*Real.log p)) -
      1.07*t*Q.theta*R.errorRate Q.l t ≤ R.infoRate Q.l t := by
  intro t frac
  let L := Real.log (p:ℝ)
  let D (b c : Fin (n*m) → Bool) : ℝ := (currentRegularBlocks A t b c)ᶜ.card
  let W (b c) := Entropy.shannon (R b c).prob
  let I (b c) := (R b c).information
  let E (b c) := ∑ j, ∑ i, (R b c).error j i
  have point (b c) : 0.424*W b c ≤ I b c + (n*currentPerBlock p m B) +
      (0.424*m*L)*D b c + (1.07*t*Q.theta)*E b c := by
    have h := wide_per_mask A hm Q big hB lists R packed b c
    change 0.424*W b c - (n*currentPerBlock p m B + D b c*(0.424*m*L)) -
      1.07*t*Q.theta*E b c ≤ I b c at h
    linarith only [h]
  have hl : Q.l ∈ Set.Icc 0 1 := ⟨by linarith only [Q.retention_lo], by linarith only [Q.retention_hi]⟩
  have lp : 0 < L := by dsimp [L]; rw [← Q.L_eq]; linarith only [big]
  have ht : t ∈ Set.Icc 0 1 := ⟨div_nonneg (by norm_num) lp.le, (div_le_iff₀ lp).2 (by
    dsimp [L]; rw [← Q.L_eq]; linarith only [big])⟩
  have avg : joint Q.l t (fun b c => 0.424*W b c) ≤
      joint Q.l t (fun b c => I b c + (n*currentPerBlock p m B) +
        (0.424*m*L)*D b c + (1.07*t*Q.theta)*E b c) :=
    MemoryBudget.mean_le hl fun b => MemoryBudget.mean_le ht (point b)
  rw [joint_scale, joint_add, joint_add, joint_add, joint_const, joint_scale, joint_scale] at avg
  have pn := (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  have pm := (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  change 0.424*(joint Q.l t W / ((n*m:ℕ):ℝ)) -
    (currentPerBlock p m B/m + joint Q.l t D/n*(0.424*L)) -
    1.07*t*Q.theta*(joint Q.l t E / ((n*m:ℕ):ℝ)) ≤ joint Q.l t I / ((n*m:ℕ):ℝ)
  push_cast
  apply (mul_le_mul_iff_of_pos_right (mul_pos pn pm)).mp
  field_simp [pn.ne', pm.ne']
  linarith only [avg]

end Nonadditivity.DeterministicEntropy.Physical

end
end


