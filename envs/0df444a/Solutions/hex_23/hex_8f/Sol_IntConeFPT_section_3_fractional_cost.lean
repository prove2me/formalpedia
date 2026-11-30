-- Prove2me | solution 1 for IntConeFPT.section_3_fractional_cost
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T15:27:34.724939+00:00
-- url     : https://prove2.me/submissions/104a840e-3254-4413-b9df-03db6f68b80d

import Mathlib.Computability.Encoding
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Bornology.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Definitions.hex_29.hex_6f.Def_IntConeFPT_Residue

set_option autoImplicit false

open scoped BigOperators
namespace FPTConeSection3

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def rowEval (a : ι → κ → F) (i : ι) (x : κ → F) : F :=
  ∑ j, a i j * x j

def satisfiesRows (a : ι → κ → F) (b : ι → F) (x : κ → F) : Prop :=
  ∀ i, rowEval a i x ≤ b i

def IsMidpointExtreme (a : ι → κ → F) (b : ι → F) (x : κ → F) : Prop :=
  satisfiesRows a b x ∧
    ∀ y z, satisfiesRows a b y → satisfiesRows a b z →
      (∀ j, y j + z j = x j + x j) → y = z

def activeRows (a : ι → κ → F) (b : ι → F) (x : κ → F) : Set ι :=
  {i | rowEval a i x = b i}

omit [Fintype ι] in
private theorem choose_pos_le (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, 0 < f i) :
    ∃ ε : F, 0 < ε ∧ ∀ i ∈ s, ε ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert i s hi ih =>
    obtain ⟨ε,hε,hbound⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    refine ⟨min ε (f i), lt_min hε (hf i (by simp)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hm
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hbound j hm)

theorem active_rows_no_kernel (a : ι → κ → F) (b : ι → F) (x v : κ → F)
    (hx : IsMidpointExtreme a b x) (hv : ∀ i ∈ activeRows a b x, rowEval a i v = 0) :
    ∀ j, v j = 0 := by
  classical
  let s : Finset ι := Finset.univ.filter (fun i => rowEval a i x < b i)
  let f (i : ι) := (b i - rowEval a i x) / (|rowEval a i v| + 1)
  have hp (i : ι) : 0 < |rowEval a i v| + 1 := by linarith [abs_nonneg (rowEval a i v)]
  obtain ⟨ε, hε, hbound⟩ := choose_pos_le s f (by
    intro i hi
    exact div_pos (sub_pos.mpr (Finset.mem_filter.mp hi).2) (hp i))
  have hcontrol (i : ι) : ε * |rowEval a i v| ≤ b i - rowEval a i x := by
    by_cases he : i ∈ activeRows a b x
    · have hv0 := hv i he
      change rowEval a i x = b i at he
      simp [hv0,he]
    · have hn : rowEval a i x < b i := lt_of_le_of_ne (hx.1 i) he
      have hb := hbound i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩)
      have hb' := (le_div_iff₀ (hp i)).mp hb
      rw [mul_add, mul_one] at hb'
      linarith
  have hplus (i : ι) : rowEval a i (fun j => x j + ε*v j) =
      rowEval a i x + ε * rowEval a i v := by
    simp only [rowEval, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hminus (i : ι) : rowEval a i (fun j => x j - ε*v j) =
      rowEval a i x - ε * rowEval a i v := by
    simp only [rowEval, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hy : satisfiesRows a b (fun j => x j + ε*v j) := by
    intro i
    rw [hplus]
    have h := mul_le_mul_of_nonneg_left (le_abs_self (rowEval a i v)) hε.le
    linarith [hcontrol i]
  have hz : satisfiesRows a b (fun j => x j - ε*v j) := by
    intro i
    rw [hminus]
    have h := mul_le_mul_of_nonneg_left (neg_le_abs (rowEval a i v)) hε.le
    rw [mul_neg] at h
    linarith [hcontrol i]
  have hsame := hx.2 _ _ hy hz (by intro j; ring)
  intro j
  have hj : x j + ε*v j = x j - ε*v j := congrFun hsame j
  have hp : ε*v j = 0 := by linarith
  exact (mul_eq_zero.mp hp).resolve_left hε.ne'

theorem active_rows_determine (a : ι → κ → F) (b : ι → F) (x y : κ → F)
    (hx : IsMidpointExtreme a b x)
    (hy : ∀ i ∈ activeRows a b x, rowEval a i y = b i) : x = y := by
  have hh := active_rows_no_kernel a b x (fun j => x j - y j) hx (fun i hi => by
    change rowEval a i x = b i at hi
    rw [show rowEval a i (fun j => x j - y j) = rowEval a i x - rowEval a i y by
      simp [rowEval, mul_sub, Finset.sum_sub_distrib], hi, hy i hi, sub_self])
  funext j
  exact sub_eq_zero.mp (hh j)

/-- No two midpoint-extreme points have the same active set. -/
theorem active_rows_injective (a : ι → κ → F) (b : ι → F) :
    Set.InjOn (activeRows a b) {x | IsMidpointExtreme a b x} := by
  intro x hx y _ h
  refine active_rows_determine a b x y hx ?_
  intro i hi
  have hm : i ∈ activeRows a b y := h ▸ hi
  exact hm

theorem finite_midpoint_extreme (a : ι → κ → F) (b : ι → F) :
    {x | IsMidpointExtreme a b x}.Finite :=
  (Set.toFinite (activeRows a b '' {x | IsMidpointExtreme a b x})).of_finite_image
    (active_rows_injective a b)

omit [Fintype ι] in
theorem midpoint_extreme_of_no_kernel (a : ι → κ → F) (b : ι → F) (x : κ → F)
    (hx : satisfiesRows a b x)
    (hker : ∀ v : κ → F, (∀ i ∈ activeRows a b x, rowEval a i v = 0) → ∀ j, v j = 0) :
    IsMidpointExtreme a b x := by
  refine ⟨hx, ?_⟩
  intro y z hy hz hmid
  have h (i : ι) : rowEval a i y + rowEval a i z =
      rowEval a i x + rowEval a i x := by
    unfold rowEval
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by rw [← mul_add, ← mul_add, hmid j])
  have hz0 := hker (fun j => y j - z j) (fun i hi => by
    change rowEval a i x = b i at hi
    have hyi := hy i
    have hzi := hz i
    have hsum := h i
    rw [show rowEval a i (fun j => y j - z j) = rowEval a i y - rowEval a i z by
      simp [rowEval, mul_sub, Finset.sum_sub_distrib]]
    linarith)
  exact funext (fun j => sub_eq_zero.mp (hz0 j))

theorem midpoint_extreme_iff_no_kernel (a : ι → κ → F) (b : ι → F) (x : κ → F) :
    IsMidpointExtreme a b x ↔
    satisfiesRows a b x ∧ (∀ v : κ → F,
      (∀ i ∈ activeRows a b x, rowEval a i v = 0) → ∀ j, v j = 0) :=
  ⟨fun h => ⟨h.1, fun v => active_rows_no_kernel a b x v h⟩,
    fun h => midpoint_extreme_of_no_kernel a b x h.1 h.2⟩

theorem ncard_midpoint_extreme_le (a : ι → κ → F) (b : ι → F) :
    {x | IsMidpointExtreme a b x}.ncard ≤ 2 ^ Fintype.card ι := by
  classical
  let := (finite_midpoint_extreme a b).fintype
  rw [Set.ncard_eq_toFinset_card' _, Set.toFinset_card, ← Fintype.card_set]
  exact Fintype.card_le_of_injective
    (fun x : {x | IsMidpointExtreme a b x} => activeRows a b x)
    (fun x y h => Subtype.ext (active_rows_injective a b x.2 y.2 h))

theorem mem_extremePoints_iff_active (a : ι → κ → F) (b : ι → F) (x : κ → F) :
    x ∈ ({y | satisfiesRows a b y} : Set (κ → F)).extremePoints F ↔
      IsMidpointExtreme a b x := by
  rw [mem_extremePoints]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro y z hy hz hmid
    have hs : x ∈ openSegment F y z := by
      refine ⟨1/2, 1/2, by positivity, by positivity, by ring, ?_⟩
      funext j
      change (1/2 : F) * y j + (1/2 : F) * z j = x j
      rw [← mul_add, hmid j]
      ring
    obtain ⟨hyx,hzx⟩ := h.2 y hy z hz hs
    exact hyx.trans hzx.symm
  · intro h
    refine ⟨h.1, ?_⟩
    intro y hy z hz hs
    obtain ⟨p,q,hp,hq,hpq,he⟩ := hs
    have ha (i : ι) : rowEval a i x = p * rowEval a i y + q * rowEval a i z := by
      rw [← he]
      simp only [rowEval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;> ring
    have hsat (i : ι) (hi : i ∈ activeRows a b x) :
        rowEval a i y = b i ∧ rowEval a i z = b i := by
      change rowEval a i x = b i at hi
      have hh : p * (b i - rowEval a i y) + q * (b i - rowEval a i z) = 0 := by
        rw [mul_sub, mul_sub, sub_add_sub_comm, ← add_mul, hpq, one_mul, ← ha i, hi, sub_self]
      have hy0 := mul_nonneg hp.le (sub_nonneg.mpr (hy i))
      have hz0 := mul_nonneg hq.le (sub_nonneg.mpr (hz i))
      exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp (show p * (b i - rowEval a i y) = 0 by linarith)).resolve_left hp.ne')).symm,
        (sub_eq_zero.mp ((mul_eq_zero.mp (show q * (b i - rowEval a i z) = 0 by linarith)).resolve_left hq.ne')).symm⟩
    exact ⟨(active_rows_determine a b x y h (fun i hi => (hsat i hi).1)).symm,
      (active_rows_determine a b x z h (fun i hi => (hsat i hi).2)).symm⟩

theorem finite_extreme_points_rows (a : ι → κ → F) (b : ι → F) :
    (({y | satisfiesRows a b y} : Set (κ → F)).extremePoints F).Finite := by
  have he : ({y | satisfiesRows a b y} : Set (κ → F)).extremePoints F =
      {x | IsMidpointExtreme a b x} := Set.ext (mem_extremePoints_iff_active a b)
  rw [he]
  exact finite_midpoint_extreme a b

/-- Finite fibers over integer projections in a given finite box, without assuming
that the real polyhedron itself has nonempty interior or that its rows are independent. -/
theorem finite_extreme_points_integer_fibers {d : ℕ} (a : ι → κ → F)
    (b : (Fin d → ℤ) → ι → F) (keep : (Fin d → ℤ) × (κ → F) → Prop)
    (L U : Fin d → ℤ)
    (hbox : ∀ x y, keep (x, y) → ∀ i, L i ≤ x i ∧ x i ≤ U i) :
    {p : (Fin d → ℤ) × (κ → F) | keep p ∧
      p.2 ∈ ({y | satisfiesRows a (b p.1) y} : Set (κ → F)).extremePoints F}.Finite := by
  let X : Set (Fin d → ℤ) := {x | ∀ i, x i ∈ Set.Icc (L i) (U i)}
  let T (x : Fin d → ℤ) : Set (κ → F) :=
    ({y | satisfiesRows a (b x) y} : Set (κ → F)).extremePoints F
  have hInt (l u : ℤ) : (Set.Icc l u).Finite := by
    refine (Set.finite_range (fun q : Fin ((u-l).toNat + 1) => l + (q.val : ℤ))).subset ?_
    intro q hq
    obtain ⟨hl,hu⟩ := hq
    have hNat : (q-l).toNat < (u-l).toNat + 1 := by omega
    exact ⟨⟨(q-l).toNat,hNat⟩, by simp; omega⟩
  have hx : X.Finite := Set.Finite.pi' (fun i => hInt (L i) (U i))
  refine (hx.biUnion (t := fun x => (Prod.mk x) '' T x)
    (fun x _ => (finite_extreme_points_rows a (b x)).image (Prod.mk x))).subset ?_
  rintro ⟨x,y⟩ ⟨hkeep,hy⟩
  exact Set.mem_iUnion₂.mpr ⟨x, hbox x y hkeep, ⟨y, hy, rfl⟩⟩

end FPTConeSection3


open scoped BigOperators Matrix
namespace FPTConeCramer

/-- The Leibniz bound, with the dimension retained in the exponent. -/
theorem det_abs_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (h : ∀ i j, |A i j| ≤ (B : ℤ)) :
    |A.det| ≤ (n.factorial * B^n : ℕ) := by
  classical
  rw [Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, A (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i, A (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (B : ℤ)^n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Units.smul_def, smul_eq_mul, abs_mul, Finset.abs_prod]
      have hs : |(↑(Equiv.Perm.sign σ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [hs, one_mul]
      simpa using
        (Finset.prod_le_prod (fun i (_ : i ∈ Finset.univ) => abs_nonneg (A (σ i) i))
          (fun i _ => h (σ i) i) :
          (∏ i : Fin n, |A (σ i) i|) ≤ ∏ _i : Fin n, (B : ℤ))
    _ = (n.factorial * B^n : ℕ) := by
      simp [Fintype.card_perm]

/-- A system of integer equalities with nonzero determinant gives an explicit
simultaneous bound on integer numerators and a common integer denominator. -/
theorem equalities_height {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (b : Fin n → ℤ) (x : Fin n → ℝ) (B : ℕ) (hnz : A.det ≠ 0)
    (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (hb : ∀ i, |b i| ≤ (B : ℤ))
    (hs : (A.map (Int.castRingHom ℝ)) *ᵥ x = fun i => (b i : ℝ)) :
    ∃ q : ℤ, q ≠ 0 ∧ |q| ≤ (n.factorial * B^n : ℕ) ∧
      ∃ p : Fin n → ℤ, (∀ i, |p i| ≤ (n.factorial * B^n : ℕ)) ∧
        ∀ i, x i = (p i : ℝ) / (q : ℝ) := by
  classical
  let C := A.map (Int.castRingHom ℝ)
  have hdet : C.det = (A.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) A).symm
  have hk := congrArg (fun v => C.adjugate *ᵥ v) hs
  change C.adjugate *ᵥ (C *ᵥ x) = _ at hk
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.cramer_eq_adjugate_mulVec] at hk
  refine ⟨A.det, hnz, det_abs_bound A B hA, fun i => (A.updateCol i b).det, ?_, ?_⟩
  · intro i
    apply det_abs_bound
    intro j k
    by_cases h : k = i
    · subst k
      simpa using hb j
    · simpa [Matrix.updateCol_apply, h] using hA j k
  · intro i
    have hi := congrFun hk i
    rw [Pi.smul_apply, smul_eq_mul, hdet, Matrix.cramer_apply] at hi
    have hm : (C.updateCol i fun j => (b j : ℝ)).det =
        ((A.updateCol i b).det : ℝ) := by
      change _ = (Int.castRingHom ℝ) ((A.updateCol i b).det)
      rw [RingHom.map_det]
      congr 1
      ext j k
      by_cases h : k = i
      · subst k; simp [C]
      · simp [C, h]
    rw [hm] at hi
    exact (eq_div_iff (Int.cast_ne_zero.mpr hnz)).2 (by rwa [mul_comm])

end FPTConeCramer


open scoped BigOperators Matrix
namespace FPTConeCramer

/-- A rectangular row family with zero common kernel contains a square
nonsingular subsystem, even when the list of available rows has repetitions. -/
theorem exists_nonsingular_rows {ι : Type*} {n : ℕ} (a : ι → Fin n → ℝ)
    (hker : ∀ v : Fin n → ℝ, (∀ i, (∑ j, a i j * v j) = 0) → v = 0) :
    ∃ s : Fin n → ι, Function.Injective s ∧
      (Matrix.of fun i j => a (s i) j : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := by
  classical
  have hspan : Submodule.span ℝ (Set.range a) = ⊤ := by
    by_contra! hne
    obtain ⟨f,hf,hle⟩ :=
      (Submodule.span ℝ (Set.range a)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    let v : Fin n → ℝ := fun j => f (Pi.single j 1)
    have hv (r : Fin n → ℝ) : (∑ j, r j * v j) = f r := by
      have he : (∑ j, r j • (Pi.single j 1 : Fin n → ℝ)) = r := by
        simpa [← Pi.single_smul'] using (LinearMap.sum_single_apply (fun _ : Fin n => ℝ) r)
      calc
        (∑ j, r j * v j) = f (∑ j, r j • (Pi.single j 1 : Fin n → ℝ)) := by
          simp [map_sum, v]
        _ = f r := congrArg f he
    have hz : v = 0 := hker v (fun i => by
      rw [hv]
      exact hle (Submodule.subset_span (Set.mem_range_self i)))
    apply hf
    apply LinearMap.ext
    intro r
    simpa [hz] using (hv r).symm
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range a)) = n := by
    rw [hspan, finrank_top, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨g,hg,_,hLI⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range a)
  let e : Fin n ≃ Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range a))) :=
    finCongr hdim.symm
  choose s hs using fun j => hg (e j)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => a (s i) j
  have hrow : A.row = g ∘ e := funext hs
  have hlin : LinearIndependent ℝ A.row := hrow ▸ hLI.comp e e.injective
  refine ⟨s, ?_, ?_⟩
  · intro i j hij
    apply hlin.injective
    change a (s i) = a (s j)
    rw [hij]
  · exact isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.vecMul_injective_iff_isUnit.mp
        (Matrix.vecMul_injective_iff.mpr hlin)))

end FPTConeCramer


open scoped BigOperators Matrix
namespace FPTConeCramer

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Scale for clearing the rational coordinates of one augmented row. -/
def rowDen (r : κ → ℚ) : ℕ := ∏ j, (r j).den

/-- Integer coefficients obtained without any inexact division. -/
def rowInt (r : κ → ℚ) (j : κ) : ℤ :=
  (r j).num * (↑(∏ i ∈ Finset.univ.erase j, (r i).den) : ℤ)

omit [DecidableEq κ] in
theorem rowDen_pos (r : κ → ℚ) : 0 < rowDen r := by
  unfold rowDen
  exact Finset.prod_pos (fun i _ => (r i).pos)

theorem rowInt_cast (r : κ → ℚ) (j : κ) :
    (rowInt r j : ℝ) = (rowDen r : ℝ) * (r j : ℝ) := by
  have hd : rowDen r = (r j).den * ∏ i ∈ Finset.univ.erase j, (r i).den :=
    (Finset.mul_prod_erase Finset.univ (fun i => (r i).den) (Finset.mem_univ j)).symm
  have hr : (r j : ℝ) = ((r j).num : ℝ) / ((r j).den : ℝ) := by
    exact_mod_cast ((Rat.num_div_den (r j)).symm)
  have hnz : ((r j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (r j).pos)
  rw [rowInt, Int.cast_mul, Int.cast_natCast, hd, Nat.cast_mul, hr]
  rw [← mul_div_assoc]
  apply (eq_div_iff hnz).2
  ac_rfl

theorem rowInt_abs_bound (r : κ → ℚ) (B : ℕ)
    (hn : ∀ i, |(r i).num| ≤ (B : ℤ)) (hd : ∀ i, (r i).den ≤ B) (j : κ) :
    |rowInt r j| ≤ (B ^ Fintype.card κ : ℕ) := by
  have hpr : (∏ i ∈ Finset.univ.erase j, (r i).den) ≤
      ∏ _i ∈ Finset.univ.erase j, B :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => hd i)
  have him : (↑(∏ i ∈ Finset.univ.erase j, (r i).den) : ℤ) ≤
      (↑(∏ _i ∈ Finset.univ.erase j, B) : ℤ) := by exact_mod_cast hpr
  have hc : (B ^ Fintype.card κ : ℕ) = B * ∏ _i ∈ Finset.univ.erase j, B := by
    simpa only [Finset.prod_const, Finset.card_univ] using
      (Finset.mul_prod_erase Finset.univ (fun _ : κ => B) (Finset.mem_univ j)).symm
  rw [rowInt, abs_mul, abs_of_nonneg (Int.natCast_nonneg _), hc, Nat.cast_mul]
  exact mul_le_mul (hn j) him (Int.natCast_nonneg _) (Int.natCast_nonneg _)

end FPTConeCramer

namespace FPTConeCramer

open scoped BigOperators Matrix

/-- Every extreme point of the real polyhedron is represented by integer
determinants of a square subsystem of active inequalities. This accommodates
lower-dimensional polyhedra, redundant inequalities and the case of dimension zero. -/
theorem extreme_point_height {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → Fin n → ℚ)
    (b : ι → ℚ) (x : Fin n → ℝ) (B : ℕ)
    (ha : ∀ i j, |(a i j).num| ≤ (B : ℤ) ∧ (a i j).den ≤ B)
    (hb : ∀ i, |(b i).num| ≤ (B : ℤ) ∧ (b i).den ≤ B)
    (hx : x ∈ ({y | FPTConeSection3.satisfiesRows
      (fun i j => (a i j : ℝ)) (fun i => (b i : ℝ)) y} : Set (Fin n → ℝ)).extremePoints ℝ) :
    let H := n.factorial * (B ^ (n+1)) ^ n
    ∃ q : ℤ, q ≠ 0 ∧ |q| ≤ (H : ℤ) ∧
      ∃ p : Fin n → ℤ, (∀ i, |p i| ≤ (H : ℤ)) ∧
        ∀ i, x i = (p i : ℝ) / (q : ℝ) := by
  classical
  let r (i : ι) : Option (Fin n) → ℚ := fun
    | none => b i
    | some j => a i j
  let ai : ι → Fin n → ℤ := fun i j => rowInt (r i) (some j)
  let bi : ι → ℤ := fun i => rowInt (r i) none
  have hh (i : ι) (j : Option (Fin n)) :
      |rowInt (r i) j| ≤ (B ^ (n+1) : ℕ) := by
    simpa using rowInt_abs_bound (r i) B (fun j => by cases j; exact (hb i).1; exact (ha i _).1)
      (fun j => by cases j; exact (hb i).2; exact (ha i _).2) j
  have hreal (i : ι) (v : Fin n → ℝ) :
      (∑ j, (ai i j : ℝ) * v j) = (rowDen (r i) : ℝ) * ∑ j, (a i j : ℝ) * v j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (rowInt (r i) (some j) : ℝ) * v j = _
    rw [rowInt_cast, mul_assoc]
  let S := FPTConeSection3.activeRows (fun i j => (a i j : ℝ)) (fun i => (b i : ℝ)) x
  have hmid := (FPTConeSection3.mem_extremePoints_iff_active
    (fun i j => (a i j : ℝ)) (fun i => (b i : ℝ)) x).mp hx
  have hker (v : Fin n → ℝ)
      (hv : ∀ i : S, (∑ j, (ai i.1 j : ℝ) * v j) = 0) : v = 0 := by
    funext j
    apply FPTConeSection3.active_rows_no_kernel _ _ x v hmid _ j
    intro i hi
    have hr := hv ⟨i,hi⟩
    rw [hreal] at hr
    exact (mul_eq_zero.mp hr).resolve_left
      (Nat.cast_ne_zero.mpr (rowDen_pos (r i)).ne')
  obtain ⟨s, _, hs⟩ := exists_nonsingular_rows (fun i : S => fun j => (ai i.1 j : ℝ)) hker
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => ai (s i).1 j
  let c : Fin n → ℤ := fun i => bi (s i).1
  have hA : A.det ≠ 0 := by
    intro h
    apply hs
    have he : (Matrix.of fun i j => (ai (s i).1 j : ℝ)) = (Int.castRingHom ℝ).mapMatrix A := rfl
    rw [he, ← RingHom.map_det, h, map_zero]
  have heq : (A.map (Int.castRingHom ℝ)) *ᵥ x = fun i => (c i : ℝ) := by
    funext i
    change (∑ j, (ai (s i).1 j : ℝ) * x j) = (rowInt (r (s i).1) none : ℝ)
    rw [hreal, rowInt_cast]
    have hh := (s i).2
    change (∑ j, (a (s i).1 j : ℝ) * x j) = (b (s i).1 : ℝ) at hh
    rw [hh]
  exact equalities_height A c x (B ^ (n+1)) hA (fun i j => hh (s i).1 (some j))
    (fun i => hh (s i).1 none) heq

end FPTConeCramer


namespace FPTConeCramer
open scoped BigOperators Matrix

theorem coordinate_bound_of_height {n H : ℕ} {q : ℤ} {p : Fin n → ℤ}
    (hq : q ≠ 0) (hp : ∀ j, |p j| ≤ (H : ℤ)) (j : Fin n) :
    |(p j : ℝ) / (q : ℝ)| ≤ (H : ℝ) := by
  have hqi : (1 : ℤ) ≤ |q| :=
    Int.add_one_le_iff.mpr (abs_pos.mpr hq)
  have hqr : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast hqi
  have hpr : |(p j : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hp j
  rw [abs_div]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hqr)).2
  exact hpr.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hqr (Nat.cast_nonneg H))

theorem satisfiesRows_closed {ι : Type*} {n : ℕ} (a : ι → Fin n → ℝ) (b : ι → ℝ) :
    IsClosed ({y | FPTConeSection3.satisfiesRows a b y} : Set (Fin n → ℝ)) := by
  change IsClosed {y : Fin n → ℝ | ∀ i, (∑ j, a i j * y j) ≤ b i}
  rw [show ({y | ∀ i, (∑ j, a i j * y j) ≤ b i} : Set (Fin n → ℝ)) =
    ⋂ i, {y : Fin n → ℝ | (∑ j, a i j * y j) ≤ b i} by ext y; simp]
  apply isClosed_iInter
  intro i
  exact isClosed_le (continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j)))
    continuous_const

theorem satisfiesRows_convex {ι : Type*} {n : ℕ} (a : ι → Fin n → ℝ) (b : ι → ℝ) :
    Convex ℝ ({y | FPTConeSection3.satisfiesRows a b y} : Set (Fin n → ℝ)) := by
  intro x hx y hy u v hu hv huv i
  have he : FPTConeSection3.rowEval a i (u • x + v • y) =
      u * FPTConeSection3.rowEval a i x + v * FPTConeSection3.rowEval a i y := by
    simp only [FPTConeSection3.rowEval, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  calc
    _ ≤ u * b i + v * b i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) hu) (mul_le_mul_of_nonneg_left (hy i) hv)
    _ = b i := by rw [← add_mul, huv, one_mul]

/-- Finite inequalities and boundedness, not supplied numerical bounds on the
feasible points, imply an explicit coordinate box from the input heights. -/
theorem bounded_polyhedron_box {ι : Type*} [Fintype ι] {n : ℕ}
    (a : ι → Fin n → ℚ) (b : ι → ℚ) (B : ℕ)
    (ha : ∀ i j, |(a i j).num| ≤ (B : ℤ) ∧ (a i j).den ≤ B)
    (hb : ∀ i, |(b i).num| ≤ (B : ℤ) ∧ (b i).den ≤ B)
    (hbounded : Bornology.IsBounded
      ({y | FPTConeSection3.satisfiesRows
        (fun i j => (a i j : ℝ)) (fun i => (b i : ℝ)) y} : Set (Fin n → ℝ))) :
    ∀ x : Fin n → ℝ,
      FPTConeSection3.satisfiesRows (fun i j => (a i j : ℝ)) (fun i => (b i : ℝ)) x →
      ∀ j, |x j| ≤ (n.factorial * (B ^ (n+1)) ^ n : ℕ) := by
  let P : Set (Fin n → ℝ) :=
    {y | FPTConeSection3.satisfiesRows (fun i j => (a i j : ℝ)) (fun i => (b i : ℝ)) y}
  let H := n.factorial * (B ^ (n+1)) ^ n
  let K : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-(H : ℝ)) (H : ℝ))
  have hKclosed : IsClosed K := isClosed_set_pi (fun _ _ => isClosed_Icc)
  have hKconvex : Convex ℝ K := convex_pi (fun _ _ => convex_Icc _ _)
  have hPclosed : IsClosed P := satisfiesRows_closed _ _
  have hPconvex : Convex ℝ P := satisfiesRows_convex _ _
  have hcompact : IsCompact P := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hPclosed, hbounded⟩
  have hvert : P.extremePoints ℝ ⊆ K := by
    intro x hx j _
    change -(H : ℝ) ≤ x j ∧ x j ≤ (H : ℝ)
    obtain ⟨q,hq,_,p,hp,he⟩ := extreme_point_height a b x B ha hb hx
    rw [he j]
    exact abs_le.mp (coordinate_bound_of_height hq hp j)
  have hsub : P ⊆ K := by
    rw [← closure_convexHull_extremePoints hcompact hPconvex]
    exact closure_minimal (convexHull_min hvert hKconvex) hKclosed
  intro x hx j
  exact abs_le.mpr (hsub hx j (Set.mem_univ j))

end FPTConeCramer


namespace FPTConeCramer
open IntConeFPT
open scoped BigOperators Matrix

/-- The actual pair layout of the published instance encoded as a single vector. -/
def flatten {d k : ℕ} (p : (Fin d → ℝ) × (Fin k → ℝ)) :
    Fin (d+k) → ℝ := Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm

def instanceRows (I : Instance) (t : Fin I.τ) :
    Fin (I.m t) → Fin (I.d+I.k) → ℚ :=
  fun i => Sum.elim (I.Aloc t i) (I.Bloc t i) ∘ finSumFinEquiv.symm

theorem flatten_rows_iff (I : Instance) (t : Fin I.τ)
    (p : (Fin I.d → ℝ) × (Fin I.k → ℝ)) :
    FPTConeSection3.satisfiesRows (fun i j => (instanceRows I t i j : ℝ))
      (fun i => (I.bloc t i : ℝ)) (flatten p) ↔ p ∈ I.P t := by
  suffices ∀ i, FPTConeSection3.rowEval (fun i j => (instanceRows I t i j : ℝ)) i
      (flatten p) = (∑ j, (I.Aloc t i j : ℝ) * p.1 j) + ∑ j, (I.Bloc t i j : ℝ) * p.2 j by
    simp [FPTConeSection3.satisfiesRows, Instance.P, this]
  intro i
  unfold FPTConeSection3.rowEval
  rw [← finSumFinEquiv.sum_comp]
  simp [instanceRows, flatten, Fintype.sum_sum_type]

theorem flatten_continuous {d k : ℕ} :
    Continuous (flatten (d:=d) (k:=k)) := by
  apply continuous_pi
  intro i
  unfold flatten
  rcases h : finSumFinEquiv.symm i with j | j
  · simp only [Function.comp_apply, h, Sum.elim_inl]
    exact (continuous_apply j).comp
      (continuous_fst : Continuous (Prod.fst : (Fin d → ℝ) × (Fin k → ℝ) → (Fin d → ℝ)))
  · simp only [Function.comp_apply, h, Sum.elim_inr]
    exact (continuous_apply j).comp
      (continuous_snd : Continuous (Prod.snd : (Fin d → ℝ) × (Fin k → ℝ) → (Fin k → ℝ)))

theorem flatten_surjective {d k : ℕ} :
    Function.Surjective (flatten (d:=d) (k:=k)) := by
  intro x
  refine ⟨⟨fun i => x (finSumFinEquiv (Sum.inl i)), fun j => x (finSumFinEquiv (Sum.inr j))⟩, ?_⟩
  funext i
  rcases h : finSumFinEquiv.symm i with j | j
  · simpa [flatten, Function.comp_apply, h] using congrArg x (finSumFinEquiv.apply_symm_apply i)
  · simpa [flatten, Function.comp_apply, h] using congrArg x (finSumFinEquiv.apply_symm_apply i)

theorem generator_polytope_compact (I : Instance) (hI : I.Valid) (t : Fin I.τ) :
    IsCompact (I.P t) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨?_, hI.bounded t⟩
  have he : I.P t = flatten ⁻¹' {y | FPTConeSection3.satisfiesRows
      (fun i j => (instanceRows I t i j : ℝ)) (fun i => (I.bloc t i : ℝ)) y} :=
    Set.ext (fun p => (flatten_rows_iff I t p).symm)
  rw [he]
  exact (satisfiesRows_closed _ _).preimage flatten_continuous

theorem instance_generator_box (I : Instance) (hI : I.Valid) (t : Fin I.τ) (B : ℕ)
    (ha : ∀ i j, |(instanceRows I t i j).num| ≤ (B : ℤ) ∧ (instanceRows I t i j).den ≤ B)
    (hb : ∀ i, |(I.bloc t i).num| ≤ (B : ℤ) ∧ (I.bloc t i).den ≤ B) :
    ∀ p ∈ I.P t, InBox ((I.d+I.k).factorial * (B ^ (I.d+I.k+1)) ^ (I.d+I.k)) p := by
  let P : Set (Fin (I.d+I.k) → ℝ) :=
    {y | FPTConeSection3.satisfiesRows (fun i j => (instanceRows I t i j : ℝ))
      (fun i => (I.bloc t i : ℝ)) y}
  have hp : P = flatten '' I.P t := by
    ext y
    obtain ⟨p,rfl⟩ := flatten_surjective y
    constructor
    · intro hy
      exact ⟨p, (flatten_rows_iff I t p).mp hy, rfl⟩
    · rintro ⟨q,hq,he⟩
      rw [← he]
      exact (flatten_rows_iff I t q).mpr hq
  have hbound : Bornology.IsBounded P := by
    rw [hp]
    exact ((generator_polytope_compact I hI t).image flatten_continuous).isBounded
  intro p hp
  have h := bounded_polyhedron_box (instanceRows I t) (I.bloc t) B ha hb hbound
    (flatten p) ((flatten_rows_iff I t p).mpr hp)
  constructor
  · intro j
    simpa [flatten] using h (finSumFinEquiv (Sum.inl j))
  · intro j
    simpa [flatten] using h (finSumFinEquiv (Sum.inr j))

def fiberRhs (I : Instance) (t : Fin I.τ) (x : Fin I.d → ℤ) (i : Fin (I.m t)) :
    ℚ := I.bloc t i - ∑ j, I.Aloc t i j * (x j : ℚ)

theorem fiber_as_rows (I : Instance) (t : Fin I.τ) (x : Fin I.d → ℤ) :
    I.fiber t x = {u | FPTConeSection3.satisfiesRows (fun i j => (I.Bloc t i j : ℝ))
      (fun i => (fiberRhs I t x i : ℝ)) u} := by
  ext u
  change (∀ i, (∑ j, (I.Aloc t i j : ℝ) * (x j : ℝ)) +
      (∑ j, (I.Bloc t i j : ℝ) * u j) ≤ (I.bloc t i : ℝ)) ↔ _
  simp only [Set.mem_ofPred_eq, FPTConeSection3.satisfiesRows, FPTConeSection3.rowEval,
    fiberRhs, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  constructor
  · intro h i
    exact by linarith [h i]
  · intro h i
    exact by linarith [h i]

theorem fiber_compact (I : Instance) (hI : I.Valid) (t : Fin I.τ) (x : Fin I.d → ℤ) :
    IsCompact (I.fiber t x) := by
  let T : Set ((Fin I.d → ℝ) × (Fin I.k → ℝ)) :=
    {p | p.1 = (fun i => (x i : ℝ))}
  have ht : IsClosed T := isClosed_eq continuous_fst continuous_const
  have he : I.fiber t x = Prod.snd '' (I.P t ∩ T) := by
    ext u
    constructor
    · intro hu
      exact ⟨(_,u), ⟨hu,rfl⟩,rfl⟩
    · rintro ⟨⟨y,v⟩,⟨hv, hy⟩,rfl⟩
      change y = (fun i => (x i : ℝ)) at hy
      simpa [Instance.fiber, hy] using hv
  rw [he]
  exact ((generator_polytope_compact I hI t).inter_right ht).image continuous_snd

theorem fiber_eq_convexHull_extremePoints (I : Instance) (hI : I.Valid) (t : Fin I.τ)
    (x : Fin I.d → ℤ) : convexHull ℝ ((I.fiber t x).extremePoints ℝ) = I.fiber t x := by
  have hfin : ((I.fiber t x).extremePoints ℝ).Finite := by
    rw [fiber_as_rows]
    exact FPTConeSection3.finite_extreme_points_rows _ _
  have hc : Convex ℝ (I.fiber t x) := by rw [fiber_as_rows]; exact satisfiesRows_convex _ _
  calc
    _ = closure (convexHull ℝ ((I.fiber t x).extremePoints ℝ)) :=
      (hfin.isClosed_convexHull ℝ).closure_eq.symm
    _ = _ := closure_convexHull_extremePoints (fiber_compact I hI t x) hc

/-- Exact second and third Section 3 combinatorial obligations, independently of LP duality. -/
theorem sr_in_hull_same_integer (I : Instance) (hI : I.Valid) (t : Fin I.τ)
    (r : Residue I.d) (g : Gen I.d I.k) (hg : g ∈ I.Sr t r) :
    g.toReal ∈ convexHull ℝ (Gen.toReal '' {v | v ∈ I.Vr t r ∧ v.1 = g.1}) := by
  have hgf : g.2 ∈ I.fiber t g.1 := hg.1
  let e : (Fin I.k → ℝ) →ᵃ[ℝ] (Fin I.d → ℝ) × (Fin I.k → ℝ) :=
    (AffineMap.const ℝ _ (fun i => (g.1 i : ℝ))).prod (AffineMap.id ℝ _)
  have him : e '' ((I.fiber t g.1).extremePoints ℝ) ⊆ Gen.toReal '' {v | v ∈ I.Vr t r ∧ v.1 = g.1} := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨(g.1,u), ⟨⟨⟨?_,hg.2⟩,hu⟩,rfl⟩,rfl⟩
    change u ∈ I.fiber t g.1
    exact extremePoints_subset hu
  apply convexHull_mono him
  rw [← e.image_convexHull, fiber_eq_convexHull_extremePoints I hI t g.1]
  exact ⟨g.2,hgf,rfl⟩

theorem pr_eq_hull_vertices (I : Instance) (hI : I.Valid) (t : Fin I.τ) (r : Residue I.d) :
    I.Pr t r = convexHull ℝ (Gen.toReal '' I.Vr t r) := by
  unfold Instance.Pr
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull _ _)
    rintro _ ⟨g,hg,rfl⟩
    exact convexHull_mono (Set.image_mono (fun _ h => h.1))
      (sr_in_hull_same_integer I hI t r g hg)
  · exact convexHull_mono (Set.image_mono (fun _ h => h.1))


private theorem rational_height_exists {ι : Type*} [Fintype ι] (r : ι → ℚ) :
    ∃ B : ℕ, ∀ i, |(r i).num| ≤ (B : ℤ) ∧ (r i).den ≤ B := by
  let B := ∑ i, ((r i).num.natAbs + (r i).den)
  refine ⟨B, fun i => ?_⟩
  have hi : (r i).num.natAbs + (r i).den ≤ B :=
    Finset.single_le_sum (f := fun j => (r j).num.natAbs + (r j).den)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hn : (r i).num.natAbs ≤ B := (Nat.le_add_right ..).trans hi
  have hd : (r i).den ≤ B := (Nat.le_add_left ..).trans hi
  refine ⟨?_,hd⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast hn

private theorem rational_row_heights_exist {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ → ℚ) (b : ι → ℚ) :
    ∃ B : ℕ, (∀ i j, |(a i j).num| ≤ (B : ℤ) ∧ (a i j).den ≤ B) ∧
      (∀ i, |(b i).num| ≤ (B : ℤ) ∧ (b i).den ≤ B) := by
  obtain ⟨B,hB⟩ := rational_height_exists
    (fun (ij : (ι × κ) ⊕ ι) => Sum.elim (fun p => a p.1 p.2) b ij)
  exact ⟨B, fun i j => hB (Sum.inl (i,j)), fun i => hB (Sum.inr i)⟩

theorem vr_finite (I : Instance) (hI : I.Valid) (t : Fin I.τ) (r : Residue I.d) :
    (I.Vr t r).Finite := by
  obtain ⟨B,ha,hb⟩ := rational_row_heights_exist (instanceRows I t) (I.bloc t)
  let H := (I.d+I.k).factorial * (B ^ (I.d+I.k+1)) ^ (I.d+I.k)
  have hbox (x : Fin I.d → ℤ) (u : Fin I.k → ℝ) (h : (x,u) ∈ I.Sr t r) :
      ∀ i, -(H : ℤ) ≤ x i ∧ x i ≤ (H : ℤ) := by
    have hi := instance_generator_box I hI t B ha hb _ h.1
    intro i
    have hx : |(x i : ℝ)| ≤ (H : ℝ) := hi.1 i
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  refine (FPTConeSection3.finite_extreme_points_integer_fibers
    (fun i j => (I.Bloc t i j : ℝ)) (fun x i => (fiberRhs I t x i : ℝ))
    (fun g => g ∈ I.Sr t r) (fun _ => -(H : ℤ)) (fun _ => (H : ℤ)) hbox).subset ?_
  intro g hg
  refine ⟨hg.1, ?_⟩
  have h := hg.2
  rwa [fiber_as_rows] at h

theorem vr_rational (I : Instance) (t : Fin I.τ) (r : Residue I.d) (g : Gen I.d I.k)
    (hg : g ∈ I.Vr t r) : ∃ q : Fin I.k → ℚ, g.2 = (fun j => (q j : ℝ)) := by
  obtain ⟨B,ha,hb⟩ := rational_row_heights_exist (I.Bloc t) (fiberRhs I t g.1)
  have hx := hg.2
  rw [fiber_as_rows] at hx
  obtain ⟨q,hq,_,p,_,hp⟩ := extreme_point_height (I.Bloc t) (fiberRhs I t g.1) g.2 B ha hb hx
  refine ⟨fun i => (p i : ℚ)/(q : ℚ), funext fun i => ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  exact hp i

end FPTConeCramer


namespace FPTConeCramer
open IntConeFPT OnlineCRS.Combine
open scoped BigOperators Matrix

private theorem chunk_length_le {α β : Type*} (l : List α) (f : α → List β)
    (i : α) (hi : i ∈ l) : (f i).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    simp only [List.mem_cons] at hi
    simp only [List.flatMap_cons, List.length_append]
    rcases hi with rfl | hi
    · omega
    · exact (ih hi).trans (Nat.le_add_left ..)

private theorem flat_length_upper {α β : Type*} (l : List α) (f : α → List β)
    (M : ℕ) (h : ∀ i ∈ l, (f i).length ≤ M) :
    (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simpa [Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

private theorem flat_length_lower {α β : Type*} (l : List α) (f : α → List β)
    (M : ℕ) (h : ∀ i ∈ l, M ≤ (f i).length) :
    l.length * M ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simpa [Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

/-- Numerical value of little-endian Boolean bits. -/
private def value : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * value bs + (if b then 1 else 0)

private theorem value_lt_pow (xs : List Bool) : value xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    simp only [value, List.length_cons, Nat.pow_succ']
    cases b
    · simp_all
    · simp only [if_true]; omega

private theorem value_encodePos (x : PosNum) :
    value (Computability.encodePosNum x) = (x : ℕ) := by
  induction x <;> simp_all [Computability.encodePosNum, value,
    PosNum.cast_bit0, PosNum.cast_bit1] <;> omega

private theorem lower_encodePos (x : PosNum) :
    2 ^ ((Computability.encodePosNum x).length - 1) ≤
      value (Computability.encodePosNum x) := by
  induction x with
  | one => decide
  | bit0 x ih =>
    have h : 0 < (Computability.encodePosNum x).length :=
      List.length_pos_iff.mpr (Computability.encodePosNum_nonempty x)
    simp only [Computability.encodePosNum, List.length_cons, Nat.add_sub_cancel, value,
      Bool.false_eq_true, if_false, Nat.add_zero]
    conv_lhs => rw [show (Computability.encodePosNum x).length =
      ((Computability.encodePosNum x).length-1).succ by omega, Nat.pow_succ']
    exact Nat.mul_le_mul_left 2 ih
  | bit1 x ih =>
    have h : 0 < (Computability.encodePosNum x).length :=
      List.length_pos_iff.mpr (Computability.encodePosNum_nonempty x)
    simp only [Computability.encodePosNum, List.length_cons, Nat.add_sub_cancel, value,
      if_true]
    conv_lhs => rw [show (Computability.encodePosNum x).length =
      ((Computability.encodePosNum x).length-1).succ by omega, Nat.pow_succ']
    omega

theorem value_encodeNat (n : ℕ) :
    value (Computability.encodeNat n) = n := by
  change value (Computability.encodeNum (n : Num)) = n
  conv_rhs => rw [← Num.to_of_nat n]
  generalize (n : Num) = x
  cases x with
  | zero => rfl
  | pos x => exact value_encodePos x

private theorem lower_encodeNat (n : ℕ)
    (h : 0 < (Computability.encodeNat n).length) :
    2 ^ ((Computability.encodeNat n).length - 1) ≤ n := by
  conv_rhs => rw [← value_encodeNat n]
  change 0 < (Computability.encodeNum (n : Num)).length at h
  change 2 ^ ((Computability.encodeNum (n : Num)).length - 1) ≤
    value (Computability.encodeNum (n : Num))
  generalize (n : Num) = a at h ⊢
  cases a with
  | zero => simp [Computability.encodeNum] at h
  | pos x => exact lower_encodePos x


/-- The exact input natural codec, including its empty encoding of zero. -/
theorem encNat_length_eq_size (n : ℕ) : (encNat n).length = Nat.size n := by
  rw [encNat, List.length_map]
  apply le_antisymm
  · by_contra! h
    have hp := Nat.pow_le_pow_right (n:=2) (by decide) (show Nat.size n ≤
      (Computability.encodeNat n).length - 1 by omega)
    exact (Nat.lt_size_self n).not_ge (hp.trans (lower_encodeNat n (by omega)))
  · apply Nat.size_le.mpr
    simpa only [value_encodeNat] using value_lt_pow (Computability.encodeNat n)

private def localEnc (I : Instance) (t : Fin I.τ) : List Sym :=
    encNat (I.m t) ++ [3] ++ RobustToDynamics.encMat (I.Aloc t) ++
      RobustToDynamics.encMat (I.Bloc t) ++ encVec (I.bloc t) ++ [3] ++
      encNat (I.deg t) ++ [3] ++ encVec (I.coeff t) ++ [3]

private theorem localEnc_le (I : Instance) (t : Fin I.τ) :
    (localEnc I t).length ≤ (encInstance I).length := by
  have he := chunk_length_le (List.finRange I.τ) (localEnc I) t (by simp)
  simp only [encInstance, List.length_append] 
  unfold localEnc at he ⊢
  omega

private theorem encVec_rat_length_le {n : ℕ} (a : Fin n → ℚ) (j : Fin n) :
    (encRat (a j)).length ≤ (encVec a).length := by
  have hh := chunk_length_le (List.finRange n) (fun j => encRat (a j) ++ [3]) j (by simp)
  simp [encVec] at *
  omega

private theorem encMat_row_length_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) :
    (encVec (A i)).length ≤ (RobustToDynamics.encMat A).length := by
  have hh := chunk_length_le (List.finRange m) (fun i => encVec (A i) ++ [3]) i (by simp)
  simp [RobustToDynamics.encMat] at *
  omega

private theorem encVec_dim_le {n : ℕ} (a : Fin n → ℚ) : n ≤ (encVec a).length := by
  simpa only [encVec, List.length_finRange, Nat.mul_one] using
    flat_length_lower (List.finRange n) (fun j => encRat (a j) ++ [3]) 1
      (fun j _ => by simp)

private theorem local_main_lengths (I : Instance) (t : Fin I.τ) :
    (RobustToDynamics.encMat (I.Aloc t)).length +
      (RobustToDynamics.encMat (I.Bloc t)).length + (encVec (I.bloc t)).length ≤
      (encInstance I).length := by
  have h := localEnc_le I t
  simp [localEnc] at h
  omega

theorem local_input_data_bound (I : Instance) (t : Fin I.τ) :
    let B : ℕ := 2 ^ (encInstance I).length
    (∀ i j, |(instanceRows I t i j).num| ≤ (B : ℤ) ∧ (instanceRows I t i j).den ≤ B) ∧
      (∀ i, |(I.bloc t i).num| ≤ (B : ℤ) ∧ (I.bloc t i).den ≤ B) := by
  let L := (encInstance I).length
  have hdim := local_main_lengths I t
  have hRat (q : ℚ) (h : (encRat q).length ≤ L) :
      |q.num| ≤ ((2 ^ L : ℕ) : ℤ) ∧ q.den ≤ 2 ^ L := by
    have hn : Nat.size q.num.natAbs ≤ L := by
      simp [encRat, encInt, encNat_length_eq_size] at h
      omega
    have hd : Nat.size q.den ≤ L := by
      simp [encRat, encInt, encNat_length_eq_size] at h
      omega
    refine ⟨?_, (Nat.size_le.mp hd).le⟩
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.size_le.mp hn).le
  constructor
  · intro i j
    change |(instanceRows I t i j).num| ≤ ((2 ^ L : ℕ) : ℤ) ∧ _ 
    apply hRat
    rcases h : finSumFinEquiv.symm j with u | u
    · have hA : (RobustToDynamics.encMat (I.Aloc t)).length ≤ L := by omega
      simpa [instanceRows, h] using
        ((encVec_rat_length_le (I.Aloc t i) u).trans (encMat_row_length_le (I.Aloc t) i)).trans hA
    · have hB : (RobustToDynamics.encMat (I.Bloc t)).length ≤ L := by omega
      simpa [instanceRows, h] using
        ((encVec_rat_length_le (I.Bloc t i) u).trans (encMat_row_length_le (I.Bloc t) i)).trans hB
  · intro i
    apply hRat
    exact (encVec_rat_length_le (I.bloc t) i).trans (by omega)

theorem dimension_le_input_length (I : Instance) (hI : I.Valid) (t : Fin I.τ) :
    I.d + I.k ≤ (encInstance I).length := by
  have hm : 0 < I.m t := by
    by_contra! h
    obtain ⟨B,ha,hb⟩ := rational_row_heights_exist (instanceRows I t) (I.bloc t)
    let H := (I.d+I.k).factorial * (B ^ (I.d+I.k+1)) ^ (I.d+I.k)
    let p : (Fin I.d → ℝ) × (Fin I.k → ℝ) := (fun _ => (H : ℝ) + 1, fun _ => 0)
    have hp : p ∈ I.P t := by
      intro i
      exact (Nat.not_lt_zero _ ((i.isLt).trans_le h)).elim
    have hh := instance_generator_box I hI t B ha hb p hp
    let j : Fin I.d := ⟨0, hI.one_le_d⟩
    have hj : |(H : ℝ) + 1| ≤ (H : ℝ) := hh.1 j
    linarith [le_abs_self ((H : ℝ) + 1)]
  let i : Fin (I.m t) := ⟨0,hm⟩
  have hd := (encVec_dim_le (I.Aloc t i)).trans (encMat_row_length_le (I.Aloc t) i)
  have hk := (encVec_dim_le (I.Bloc t i)).trans (encMat_row_length_le (I.Bloc t) i)
  have hloc := local_main_lengths I t
  omega

theorem gen_encoding_bound {d k P : ℕ} (x : Fin d → ℤ) (u : Fin k → ℚ)
    (hx : ∀ i, (x i).natAbs ≤ 2 ^ P)
    (hn : ∀ j, (u j).num.natAbs ≤ 2 ^ P) (hd : ∀ j, (u j).den ≤ 2 ^ P) :
    (encGen x u).length ≤ (d+k) * (2*P+5) := by
  have hs (n : ℕ) (h : n ≤ 2 ^ P) : (encNat n).length ≤ P+1 := by
    rw [encNat_length_eq_size]
    exact (Nat.size_le_size h).trans (Nat.size_pow.le)
  have hi : (encIntVec x).length ≤ d * (2*P+5) := by
    simpa only [encIntVec, List.length_finRange] using
      flat_length_upper (List.finRange d) (fun i => encInt (x i) ++ [3]) (2*P+5)
        (fun i _ => by simp [encInt]; have h := hs _ (hx i); omega)
  have hq : (encVec u).length ≤ k * (2*P+5) := by
    simpa only [encVec, List.length_finRange] using
      flat_length_upper (List.finRange k) (fun j => encRat (u j) ++ [3]) (2*P+5)
        (fun j _ => by
          simp [encRat, encInt]
          have h1 := hs _ (hn j)
          have h2 := hs _ (hd j)
          omega)
  simp only [encGen, List.length_append, Nat.add_mul]
  exact Nat.add_le_add hi hq

end FPTConeCramer

namespace FPTConeCramer
open IntConeFPT OnlineCRS.Combine
open scoped BigOperators Matrix

/-- Integral systems need no second denominator-clearing factor. -/
theorem integer_extreme_point_height {ι : Type*} [Fintype ι] {n : ℕ}
    (a : ι → Fin n → ℤ) (b : ι → ℤ) (x : Fin n → ℝ) (B : ℕ)
    (ha : ∀ i j, |a i j| ≤ (B : ℤ))
    (hb : ∀ i, |b i| ≤ (B : ℤ))
    (hx : x ∈ ({y | FPTConeSection3.satisfiesRows
      (fun i j => (a i j : ℝ)) (fun i => (b i : ℝ)) y} : Set (Fin n → ℝ)).extremePoints ℝ) :
    let H := n.factorial * B ^ n
    ∃ q : ℤ, q ≠ 0 ∧ |q| ≤ (H : ℤ) ∧
      ∃ p : Fin n → ℤ, (∀ i, |p i| ≤ (H : ℤ)) ∧
        ∀ i, x i = (p i : ℝ) / (q : ℝ) := by
  let S := FPTConeSection3.activeRows (fun i j => (a i j : ℝ)) (fun i => (b i : ℝ)) x
  have hmid := (FPTConeSection3.mem_extremePoints_iff_active
    (fun i j => (a i j : ℝ)) (fun i => (b i : ℝ)) x).mp hx
  have hker (v : Fin n → ℝ)
      (hv : ∀ i : S, (∑ j, (a i.1 j : ℝ) * v j) = 0) : v = 0 := by
    funext j
    exact FPTConeSection3.active_rows_no_kernel _ _ x v hmid (fun i hi => hv ⟨i,hi⟩) j
  obtain ⟨s, _, hs⟩ := exists_nonsingular_rows (fun i : S => fun j => (a i.1 j : ℝ)) hker
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => a (s i).1 j
  let c : Fin n → ℤ := fun i => b (s i).1
  have hA : A.det ≠ 0 := by
    intro h
    apply hs
    have he : (Matrix.of fun i j => (a (s i).1 j : ℝ)) = (Int.castRingHom ℝ).mapMatrix A := rfl
    rw [he, ← RingHom.map_det, h, map_zero]
  exact equalities_height A c x B hA (fun i j => ha (s i).1 j)
    (fun i => hb (s i).1) (funext fun i => (s i).2)

private def augRow (I : Instance) (t : Fin I.τ) (i : Fin (I.m t)) :
    Option (Fin I.d ⊕ Fin I.k) → ℚ := fun
  | none => I.bloc t i
  | some (Sum.inl j) => I.Aloc t i j
  | some (Sum.inr j) => I.Bloc t i j

private def integerFiberRhs (I : Instance) (t : Fin I.τ) (x : Fin I.d → ℤ)
    (i : Fin (I.m t)) : ℤ :=
  rowInt (augRow I t i) none - ∑ j, rowInt (augRow I t i) (some (Sum.inl j)) * x j

theorem fiber_as_integerRows (I : Instance) (t : Fin I.τ) (x : Fin I.d → ℤ) :
    I.fiber t x = {u | FPTConeSection3.satisfiesRows
      (fun i j => (rowInt (augRow I t i) (some (Sum.inr j)) : ℝ))
      (fun i => (integerFiberRhs I t x i : ℝ)) u} := by
  ext u
  rw [fiber_as_rows]
  simp only [Set.mem_ofPred_eq, FPTConeSection3.satisfiesRows, FPTConeSection3.rowEval]
  apply forall_congr'
  intro i
  let D : ℝ := rowDen (augRow I t i)
  have hD : 0 < D := Nat.cast_pos.mpr (rowDen_pos (augRow I t i))
  have hEntry (j : Fin I.k) :
      (rowInt (augRow I t i) (some (Sum.inr j)) : ℝ) = D * (I.Bloc t i j : ℝ) :=
    rowInt_cast _ _
  have hL :
      (∑ j : Fin I.k, (rowInt (augRow I t i) (some (Sum.inr j)) : ℝ) * u j) =
        D * ∑ j : Fin I.k, (I.Bloc t i j : ℝ) * u j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [hEntry j, mul_assoc])
  have hEntryA (j : Fin I.d) :
      (rowInt (augRow I t i) (some (Sum.inl j)) : ℝ) = D * (I.Aloc t i j : ℝ) :=
    rowInt_cast _ _
  have hEntryB : (rowInt (augRow I t i) none : ℝ) = D * (I.bloc t i : ℝ) := rowInt_cast _ _
  have hR : (integerFiberRhs I t x i : ℝ) = D * (fiberRhs I t x i : ℝ) := by
    simp only [integerFiberRhs, fiberRhs, Int.cast_sub, Int.cast_sum, Int.cast_mul,
      Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, mul_sub, hEntryB]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [hEntryA j, mul_assoc])
  rw [hL, hR]
  exact (mul_le_mul_iff_of_pos_left hD).symm

theorem integralFiber_data_bounds (I : Instance) (t : Fin I.τ) (x : Fin I.d → ℤ)
    (B H : ℕ)
    (ha : ∀ i j, |(instanceRows I t i j).num| ≤ (B : ℤ) ∧ (instanceRows I t i j).den ≤ B)
    (hb : ∀ i, |(I.bloc t i).num| ≤ (B : ℤ) ∧ (I.bloc t i).den ≤ B)
    (hx : ∀ j, |x j| ≤ (H : ℤ)) :
    let A := B ^ (I.d+I.k+1)
    (∀ i j, |rowInt (augRow I t i) (some (Sum.inr j))| ≤ (A : ℤ)) ∧
    (∀ i, |integerFiberRhs I t x i| ≤ (A * (1 + I.d * H) : ℕ)) := by
  let A := B ^ (I.d+I.k+1)
  have ha' (i : Fin (I.m t)) (j : Option (Fin I.d ⊕ Fin I.k)) :
      |(augRow I t i j).num| ≤ (B : ℤ) ∧ (augRow I t i j).den ≤ B := by
    rcases j with _ | (j | j)
    · exact hb i
    · simpa [augRow,instanceRows] using ha i (finSumFinEquiv (Sum.inl j))
    · simpa [augRow,instanceRows] using ha i (finSumFinEquiv (Sum.inr j))
  have hscaled (i : Fin (I.m t)) (j : Option (Fin I.d ⊕ Fin I.k)) :
      |rowInt (augRow I t i) j| ≤ (A : ℤ) := by
    simpa [A, Fintype.card_sum] using
      rowInt_abs_bound (augRow I t i) B (fun j => (ha' i j).1) (fun j => (ha' i j).2) j
  refine ⟨fun i j => hscaled i _, ?_⟩
  intro i
  let e : Fin I.d → ℤ := fun j => rowInt (augRow I t i) (some (Sum.inl j)) * x j
  change |rowInt (augRow I t i) none - ∑ j, e j| ≤ _
  calc
    _ ≤ |rowInt (augRow I t i) none| + |∑ j, e j| := abs_sub _ _
    _ ≤ (A : ℤ) + ∑ j, |e j| :=
      add_le_add (hscaled i _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (A : ℤ) + ∑ _j : Fin I.d, (A : ℤ) * (H : ℤ) := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro j _
      change |rowInt (augRow I t i) (some (Sum.inl j)) * x j| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hscaled i _) (hx j) (abs_nonneg _) (Int.natCast_nonneg A)
    _ = (A * (1+I.d*H) : ℕ) := by
      simp
      ring

end FPTConeCramer

namespace FPTConeCramer
open IntConeFPT OnlineCRS.Combine
open scoped BigOperators Matrix

private theorem factorial_pow_bound {n L : ℕ} (h : n ≤ L) : n.factorial ≤ 2 ^ (L*L) := by
  calc
    _ ≤ n^n := n.factorial_le_pow
    _ ≤ (2^L)^n := Nat.pow_le_pow_left (h.trans (L.lt_two_pow_self).le) _
    _ = 2 ^ (L*n) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L h)

private theorem poly_bound_powers {n L : ℕ} (hL : 2 ≤ L) (hn : n ≤ L) :
    let A : ℕ := (2 ^ L) ^ (n+1)
    let H := n.factorial * A^n
    A ≤ 2 ^ (2*L^2) ∧ H ≤ 2 ^ (3*L^3) := by
  let A : ℕ := (2 ^ L) ^ (n+1)
  have hA : A ≤ 2 ^ (2*L^2) := by
    change (2^L)^(n+1) ≤ _
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      L*(n+1) ≤ L*(2*L) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*L^2 := by ring
  refine ⟨hA, ?_⟩
  calc
    n.factorial * A^n ≤ 2^(L*L) * (2^(2*L^2))^n :=
      Nat.mul_le_mul (factorial_pow_bound hn) (Nat.pow_le_pow_left hA _)
    _ = 2^(L*L + (2*L^2)*n) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2^(3*L^3) := by
      apply Nat.pow_le_pow_right (by decide)
      have hh : (2*L^2)*n ≤ (2*L^2)*L := Nat.mul_le_mul_left _ hn
      have hl : L*L ≤ L^3 := by
        calc
          L*L = L^2 := by ring
          _ ≤ L^3 := Nat.pow_le_pow_right (by omega) (by decide)
      calc
        _ ≤ L^3 + (2*L^2)*L := Nat.add_le_add hl hh
        _ = _ := by ring

private theorem fiber_bound_powers {d L A H : ℕ} (hL : 2 ≤ L) (hd : d ≤ L)
    (hA : A ≤ 2 ^ (2*L^2)) (hH : H ≤ 2 ^ (3*L^3)) :
    A * (1 + d*H) ≤ 2 ^ (7*L^3) := by
  have hx : 1 + d*H ≤ 2^(1+L+3*L^3) := by
    have hh : d*H ≤ 2^L * 2^(3*L^3) :=
      Nat.mul_le_mul (hd.trans (L.lt_two_pow_self).le) hH
    rw [← pow_add] at hh
    rw [show 1+L+3*L^3 = (L+3*L^3)+1 by omega, pow_succ]
    have hp : 0 < 2^(L+3*L^3) := by positivity
    omega
  calc
    _ ≤ 2 ^ (2*L^2) * 2 ^ (1+L+3*L^3) := Nat.mul_le_mul hA hx
    _ = 2 ^ (2*L^2+(1+L+3*L^3)) := by rw [← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have h23 : L^2 ≤ L^3 := Nat.pow_le_pow_right (by omega) (by decide)
      have h13 : L ≤ L^3 := by
        calc
          L = L^1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
      have h1 : 1 ≤ L^3 := Nat.succ_le_of_lt (by positivity)
      omega

private theorem fiber_det_bound {k L : ℕ} (hL : 2 ≤ L) (hk : k ≤ L) :
    k.factorial * (2 ^ (7*L^3)) ^ k ≤ 2 ^ (8*L^4) := by
  calc
    _ ≤ 2^(L*L) * (2^(7*L^3))^k := Nat.mul_le_mul_right _ (factorial_pow_bound hk)
    _ = 2^(L*L + (7*L^3)*k) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have h24 : L*L ≤ L^4 := by
        calc
          _ = L^2 := by ring
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
      have hp := Nat.mul_le_mul_left (7*L^3) hk
      calc
        _ ≤ L^4 + (7*L^3)*L := Nat.add_le_add h24 hp
        _ = _ := by ring

private theorem reduced_rat_witness (p q : ℤ) (hq : q ≠ 0) :
    let r := Rat.divInt p q
    r.num.natAbs ≤ p.natAbs ∧ r.den ≤ q.natAbs := by
  dsimp
  have hd := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd p q)
  refine ⟨?_, Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (by simpa using hd)⟩
  by_cases hp : p = 0
  · simp [hp]
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hp) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd p hq))

private theorem instance_length_at_least_two (I : Instance) :
    2 ≤ (encInstance I).length := by
  simp only [encInstance, List.length_append, List.length_singleton]
  omega

private theorem compressed_gen_length {L n : ℕ} (hL : 2 ≤ L) (hn : n ≤ L) :
    n * (2*(8*L^4)+5) ≤ L^10 := by
  have h1 : 1 ≤ L^4 := Nat.succ_le_of_lt (by positivity)
  have hh : 21 ≤ L^5 :=
    (by decide : 21 ≤ 2^5).trans (Nat.pow_le_pow_left hL _)
  calc
    _ ≤ L * (21*L^4) := Nat.mul_le_mul hn (by omega)
    _ ≤ L * (L^5 * L^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh)
    _ = _ := by rw [← pow_add, ← pow_succ']

/-- Exact first clause, including the official binary output length. -/
theorem vr_finite_polynomial_encoding :
    ∃ C : ℕ, ∀ I : Instance, I.Valid → ∀ (t : Fin I.τ) (r : Residue I.d),
    (I.Vr t r).Finite ∧
    (∀ g ∈ I.Vr t r, ∃ q : Fin I.k → ℚ, g.2 = (fun j => (q j : ℝ)) ∧
      (encGen g.1 q).length ≤ (encInstance I).length ^ C) := by
  refine ⟨10, fun I hI t r => ⟨vr_finite I hI t r, ?_⟩⟩
  intro g hg
  let L := (encInstance I).length
  let n := I.d+I.k
  let B : ℕ := 2 ^ L
  let A := B ^ (n+1)
  let H := n.factorial * A^n
  have hL : 2 ≤ L := instance_length_at_least_two I
  have hn : n ≤ L := dimension_le_input_length I hI t
  have hd : I.d ≤ L := (Nat.le_add_right ..).trans hn
  have hk : I.k ≤ L := (Nat.le_add_left ..).trans hn
  have ⟨hA, hH⟩ := poly_bound_powers hL hn
  have ⟨ha,hb⟩ := local_input_data_bound I t
  have hbox := instance_generator_box I hI t B ha hb g.toReal hg.1.1
  have hx (j : Fin I.d) : |g.1 j| ≤ (H : ℤ) := by
    have he : |(g.1 j : ℝ)| ≤ (H : ℝ) := hbox.1 j
    exact_mod_cast he
  have ⟨hfa,hfb⟩ := integralFiber_data_bounds I t g.1 B H ha hb hx
  have hT : A*(1+I.d*H) ≤ 2^(7*L^3) := fiber_bound_powers hL hd hA hH
  have hA' : A ≤ A * (1+I.d*H) := by
    calc
      _ = A * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hfA (i : Fin (I.m t)) (j : Fin I.k) :
      |rowInt (augRow I t i) (some (Sum.inr j))| ≤ ((2^(7*L^3) : ℕ) : ℤ) :=
    (hfa i j).trans (by exact_mod_cast hA'.trans hT)
  have hfB (i : Fin (I.m t)) : |integerFiberRhs I t g.1 i| ≤ ((2^(7*L^3) : ℕ) : ℤ) :=
    (hfb i).trans (by exact_mod_cast hT)
  have hu := hg.2
  rw [fiber_as_integerRows] at hu
  obtain ⟨q,hq,hqh,p,hph,he⟩ := integer_extreme_point_height _ _ g.2 _ hfA hfB hu
  let u : Fin I.k → ℚ := fun j => Rat.divInt (p j) q
  refine ⟨u, funext (fun j => ?_), ?_⟩
  · exact (he j).trans (Rat.cast_divInt_of_ne_zero (p j) (Int.cast_ne_zero.mpr hq)).symm
  have hh := fiber_det_bound hL hk
  have hp (j : Fin I.k) : (p j).natAbs ≤ 2^(8*L^4) := by
    refine le_trans ?_ hh
    simpa only [← Int.natCast_natAbs, Nat.cast_le] using hph j
  have hq' : q.natAbs ≤ 2^(8*L^4) := by
    refine le_trans ?_ hh
    simpa only [← Int.natCast_natAbs, Nat.cast_le] using hqh
  have hg' (j : Fin I.d) : (g.1 j).natAbs ≤ 2^(8*L^4) := by
    have hgH : (g.1 j).natAbs ≤ H := by
      simpa only [← Int.natCast_natAbs, Nat.cast_le] using hx j
    refine hgH.trans (hH.trans (Nat.pow_le_pow_right (by decide) ?_))
    have h4 : L^3 ≤ L^4 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  exact (gen_encoding_bound g.1 u hg' (fun j => (reduced_rat_witness _ _ hq).1.trans (hp j))
    (fun j => (reduced_rat_witness _ _ hq).2.trans hq')).trans (compressed_gen_length hL hn)

end FPTConeCramer

open scoped BigOperators
namespace FPTConeLPTail
variable {ι : Type*} [Fintype ι]

/-- Eliminate a single unrestricted real unknown. -/
theorem eliminate_one (b d : ι → ℝ) :
    (∃ x : ℝ, ∀ i, b i * x + d i ≤ 0) ↔
    (∀ i, b i = 0 → d i ≤ 0) ∧
    (∀ i j, b i < 0 → 0 < b j → b j * d i - b i * d j ≤ 0) := by
  classical
  have lo (i : ι) (hi : b i < 0) (x : ℝ) :
      b i * x + d i ≤ 0 ↔ d i / (-b i) ≤ x := by
    rw [div_le_iff₀ (neg_pos.mpr hi)]
    constructor <;> intro h <;> nlinarith only [h]
  have up (i : ι) (hi : 0 < b i) (x : ℝ) :
      b i * x + d i ≤ 0 ↔ x ≤ -d i / b i := by
    rw [le_div_iff₀ hi]
    constructor <;> intro h <;> nlinarith only [h]
  have cmp (i j : ι) (hi : b i < 0) (hj : 0 < b j) :
      d i / (-b i) ≤ -d j / b j ↔ b j * d i - b i * d j ≤ 0 := by
    rw [div_le_div_iff₀ (neg_pos.mpr hi) hj]
    constructor <;> intro h <;> nlinarith only [h]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨fun i hi => by simpa [hi] using h i, fun i j hi hj =>
      (cmp i j hi hj).mp ((lo i hi x).mp (h i) |>.trans ((up j hj x).mp (h j)))⟩
  · rintro ⟨hz,hc⟩
    let L := (Finset.univ.filter fun i => b i < 0).image fun i => d i / (-b i)
    let U := (Finset.univ.filter fun i => 0 < b i).image fun i => -d i / b i
    have het (x : ℝ) (hl : ∀ y ∈ L, y ≤ x) (hu : ∀ y ∈ U, x ≤ y) :
        ∀ i, b i * x + d i ≤ 0 := by
      intro i
      rcases lt_trichotomy (b i) 0 with h | h | h
      · exact (lo i h x).mpr (hl _ (Finset.mem_image.mpr ⟨i, by simp [h], rfl⟩))
      · simpa [h] using hz i h
      · exact (up i h x).mpr (hu _ (Finset.mem_image.mpr ⟨i, by simp [h], rfl⟩))
    by_cases hL : L.Nonempty
    · refine ⟨L.max' hL, het _ (fun y hy => Finset.le_max' _ _ hy) ?_⟩
      intro y hy
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.max'_mem L hL)
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      rw [← he]
      have hi' : b i < 0 := (Finset.mem_filter.mp hi).2
      have hj' : 0 < b j := (Finset.mem_filter.mp hj).2
      exact (cmp i j hi' hj').mpr (hc i j hi' hj')
    · have hL' (y : ℝ) (hy : y ∈ L) : False := hL ⟨y,hy⟩
      by_cases hU : U.Nonempty
      · exact ⟨U.min' hU, het _ (fun y hy => (hL' y hy).elim)
          (fun y hy => Finset.min'_le _ _ hy)⟩
      · exact ⟨0, het _ (fun y hy => (hL' y hy).elim)
          (fun y hy => (hU ⟨y,hy⟩).elim)⟩


/-- A homogeneous rational system stays homogeneous and rational after projecting
away finitely many unrestricted variables. -/
theorem project (n m : ℕ) {J : Type} [Fintype J]
    (A : J → Fin m → ℚ) (B : J → Fin n → ℚ) :
    ∃ (q : ℕ) (C : Fin q → Fin n → ℚ),
    ∀ p : Fin n → ℝ,
      (∃ x : Fin m → ℝ, ∀ i, (∑ k, (A i k : ℝ) * x k) +
        (∑ k, (B i k : ℝ) * p k) ≤ 0) ↔
      ∀ l, (∑ k, (C l k : ℝ) * p k) ≤ 0 := by
  classical
  induction m generalizing J with
  | zero =>
    let e := Fintype.equivFin J
    refine ⟨_, fun l => B (e.symm l), ?_⟩
    intro p
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    constructor
    · rintro ⟨x,h⟩ l
      exact h _
    · intro h
      refine ⟨Fin.elim0, fun i => ?_⟩
      simpa using h (e i)
  | succ m ih =>
    let b (i : J) := A i 0
    let J₀ := {i : J // b i = 0}
    let JNeg := {i : J // b i < 0}
    let JPos := {i : J // 0 < b i}
    let A' : J₀ ⊕ (JNeg × JPos) → Fin m → ℚ
      | .inl i => fun k => A i k.succ
      | .inr ij => fun k => b ij.2 * A ij.1 k.succ - b ij.1 * A ij.2 k.succ
    let B' : J₀ ⊕ (JNeg × JPos) → Fin n → ℚ
      | .inl i => B i
      | .inr ij => fun k => b ij.2 * B ij.1 k - b ij.1 * B ij.2 k
    let : Fintype J₀ := inferInstanceAs (Fintype {i : J // b i = 0})
    let : Fintype JNeg := inferInstanceAs (Fintype {i : J // b i < 0})
    let : Fintype JPos := inferInstanceAs (Fintype {i : J // 0 < b i})
    obtain ⟨q,C,hC⟩ := ih A' B'
    refine ⟨q,C, fun p => Iff.trans ?_ (hC p)⟩
    let d (y : Fin m → ℝ) (i : J) :=
      (∑ k, (A i k.succ : ℝ) * y k) + ∑ k, (B i k : ℝ) * p k
    have ht (x : Fin (m+1) → ℝ) (i : J) :
        (∑ k, (A i k : ℝ) * x k) + (∑ k, (B i k : ℝ) * p k) =
        (b i : ℝ) * x 0 + d (fun k => x k.succ) i := by
      rw [Fin.sum_univ_succ]
      simp only [d,b,add_assoc]
    have hp (y : Fin m → ℝ) (i : JNeg) (j : JPos) :
        (∑ k, (A' (.inr (i,j)) k : ℝ) * y k) +
          (∑ k, (B' (.inr (i,j)) k : ℝ) * p k) =
          (b j : ℝ) * d y i - (b i : ℝ) * d y j := by
      simp only [A', B', Rat.cast_sub, Rat.cast_mul, sub_mul,
        Finset.sum_sub_distrib, d, mul_add, Finset.mul_sum, mul_assoc]
      ring
    have hh (y : Fin m → ℝ) :
        (∃ z : ℝ, ∀ i, (b i : ℝ) * z + d y i ≤ 0) ↔
        ∀ l, (∑ k, (A' l k : ℝ) * y k) + (∑ k, (B' l k : ℝ) * p k) ≤ 0 := by
      rw [eliminate_one]
      constructor
      · rintro ⟨hz, hp'⟩ (i|⟨i,j⟩)
        · exact hz i (by exact_mod_cast i.property)
        · rw [hp]
          exact hp' i j (by exact_mod_cast i.property) (by exact_mod_cast j.property)
      · intro h
        refine ⟨fun i hi => h (.inl ⟨i, by exact_mod_cast hi⟩), fun i j hi hj => ?_⟩
        let ii : JNeg := ⟨i, by exact_mod_cast hi⟩
        let jj : JPos := ⟨j, by exact_mod_cast hj⟩
        exact (hp y ii jj) ▸ h (.inr (ii,jj))
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨_, (hh (fun k => x k.succ)).mp ⟨x 0, fun i => ?_⟩⟩
      rw [← ht]; exact hx i
    · rintro ⟨y,hy⟩
      obtain ⟨z,hz⟩ := (hh y).mpr hy
      refine ⟨Fin.cons z y, fun i => ?_⟩
      rw [ht]
      simpa using hz i


def eval {n : ℕ} (a : Fin n → ℚ) (x : Fin n → ℝ) : ℝ :=
  ∑ j, (a j : ℝ) * x j

def cost {m : ℕ} (c : Fin m → ℚ) (w : Fin m → ℝ) : ℝ := eval c w

def feasible {m n : ℕ} (a : Fin m → Fin n → ℚ)
    (x : Fin n → ℝ) (w : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ j, (∑ i, (a i j : ℝ) * w i) = x j

set_option maxHeartbeats 1800000 in
/-- Rational description of the epigraph witnessed by finitely many nonnegative weights. -/
theorem epigraph_rows {m n : ℕ} (a : Fin m → Fin n → ℚ) (c : Fin m → ℚ) :
    ∃ (q : ℕ) (D : Fin q → Fin n → ℚ) (e : Fin q → ℚ),
    ∀ (x : Fin n → ℝ) (s : ℝ),
      (∃ w, feasible a x w ∧ cost c w ≤ s) ↔
      ∀ j, eval (D j) x + (e j : ℝ) * s ≤ 0 := by
  classical
  let J := Option (Fin m ⊕ (Fin n × Bool))
  let A : J → Fin m → ℚ
    | none => c
    | some (.inl i) => fun k => if i = k then -1 else 0
    | some (.inr (j, true)) => fun i => a i j
    | some (.inr (j, false)) => fun i => -a i j
  let B : J → Fin (n+1) → ℚ
    | none => Fin.cons (-1) 0
    | some (.inl _) => 0
    | some (.inr (j, true)) => Fin.cons 0 (fun k => if j = k then -1 else 0)
    | some (.inr (j, false)) => Fin.cons 0 (fun k => if j = k then 1 else 0)
  have hsum {v : ℕ} (j : Fin v) (f : Fin v → ℝ) (z : ℚ) :
      (∑ k, (((if j = k then z else 0) : ℚ) : ℝ) * f k) = (z : ℝ) * f j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k hk hkj; simp [Ne.symm hkj]
    · simp
  obtain ⟨q,C,hC⟩ := project (n+1) m A B
  refine ⟨q, fun j k => C j k.succ, fun j => C j 0, fun x s => ?_⟩
  have hsys (w : Fin m → ℝ) :
      (∀ j, (∑ k, (A j k : ℝ) * w k) +
        (∑ k, (B j k : ℝ) * (Fin.cons (α := fun _ => ℝ) s x) k) ≤ 0) ↔
       feasible a x w ∧ cost c w ≤ s := by
    have hnone : ((∑ k, (A none k : ℝ) * w k) +
        (∑ k, (B none k : ℝ) * (Fin.cons (α := fun _ => ℝ) s x) k) ≤ 0) ↔ cost c w ≤ s := by
      rw [Fin.sum_univ_succ]
      simp [A,B,cost,eval, ← sub_eq_add_neg]
    have hneg (i : Fin m) : ((∑ k, (A (some (.inl i)) k : ℝ) * w k) +
        (∑ k, (B (some (.inl i)) k : ℝ) * (Fin.cons (α := fun _ => ℝ) s x) k) ≤ 0) ↔ 0 ≤ w i := by
      simp only [A,B,Pi.zero_apply,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero,hsum]
      simp
    have hupper (i : Fin n) :
        ((∑ k, (A (some (.inr (i,true))) k : ℝ) * w k) +
        (∑ k, (B (some (.inr (i,true))) k : ℝ) * (Fin.cons (α := fun _ => ℝ) s x) k) ≤ 0)
        ↔ (∑ k, (a k i : ℝ) * w k) ≤ x i := by
      rw [Fin.sum_univ_succ]
      simp [A,B,hsum, ← sub_eq_add_neg]
    have hlower (i : Fin n) :
        ((∑ k, (A (some (.inr (i,false))) k : ℝ) * w k) +
        (∑ k, (B (some (.inr (i,false))) k : ℝ) * (Fin.cons (α := fun _ => ℝ) s x) k) ≤ 0)
        ↔ x i ≤ (∑ k, (a k i : ℝ) * w k) := by
      rw [Fin.sum_univ_succ]
      simp [A,B,hsum, neg_mul, Finset.sum_neg_distrib, add_comm, ← sub_eq_add_neg]
    constructor
    · intro h
      exact ⟨⟨fun i => (hneg i).mp (h (some (.inl i))), fun i =>
        le_antisymm ((hupper i).mp (h (some (.inr (i,true))))) ((hlower i).mp (h (some (.inr (i,false)))))⟩, hnone.mp (h none)⟩
    · rintro ⟨⟨hn,he⟩,hc⟩ j
      rcases j with _|(_|⟨i,_|_⟩)
      · exact hnone.mpr hc
      · exact (hneg _).mpr (hn _)
      · exact (hlower i).mpr (he i).ge
      · exact (hupper i).mpr (he i).le
  refine (exists_congr fun w => (hsys w).symm).trans ((hC (Fin.cons (α := fun _ => ℝ) s x)).trans ?_)
  simp only [eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp only [add_comm]


def score {n : ℕ} (p x : Fin n → ℝ) : ℝ := ∑ j, p j * x j

def Dual {n m : ℕ} (a : Fin m → Fin n → ℚ) (c : Fin m → ℚ) (p : Fin n → ℝ) :=
  ∀ i, score p (fun j => (a i j : ℝ)) ≤ (c i : ℝ)

theorem weak_duality {n m : ℕ} {a : Fin m → Fin n → ℚ} {c : Fin m → ℚ}
    {p x : Fin n → ℝ} {w : Fin m → ℝ}
    (hp : Dual a c p) (hw : feasible a x w) :
    score p x ≤ cost c w := by
  unfold score cost eval
  have h : (∑ j, p j * x j) = ∑ i, w i * score p (fun j => (a i j : ℝ)) := by
    simp only [score, ← hw.2, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    funext i
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_comm (c i : ℝ)]
    exact mul_le_mul_of_nonneg_left (hp i) (hw.1 i)

theorem dual_nonempty {n m : ℕ} (a : Fin m → Fin n → ℚ) (c : Fin m → ℚ)
    (k : Fin n) (hk : ∀ i, a i k = 1) :
    ∃ p, Dual a c p := by
  classical
  let L : ℝ := -(∑ i, |(c i : ℝ)|)
  refine ⟨fun j => if j = k then L else 0, fun i => ?_⟩
  have hL : L ≤ (c i : ℝ) := by
    have H : |(c i : ℝ)| ≤ ∑ j, |(c j : ℝ)| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (c j : ℝ)) (Finset.mem_univ i)
    dsimp [L]
    linarith [neg_abs_le (c i : ℝ)]
  simpa [score, apply_ite (fun z : ℝ => z * (a i _) ), ite_mul, hk] using hL

theorem feasible_unit {m n : ℕ} (a : Fin m → Fin n → ℚ) (c : Fin m → ℚ)
    (i : Fin m) :
    ∃ w, feasible a (fun j => (a i j : ℝ)) w ∧ cost c w ≤ (c i : ℝ) := by
  classical
  refine ⟨fun k => if k = i then 1 else 0, ⟨fun j => ?_, fun j => ?_⟩, ?_⟩
  · by_cases h : j = i <;> simp [h]
  · simp [mul_ite]
  · simp [cost, eval, mul_ite]

theorem epigraph_dual {n m : ℕ} (a : Fin m → Fin n → ℚ) (c : Fin m → ℚ)
    (p₀ : Fin n → ℝ) (h₀ : Dual a c p₀) (x : Fin n → ℝ) (s : ℝ) :
    (∃ w, feasible a x w ∧ cost c w ≤ s) ↔
    ∀ p, Dual a c p → score p x ≤ s := by
  classical
  constructor
  · rintro ⟨w, hw, hs⟩ p hp
    exact (weak_duality hp hw).trans hs
  intro hdual
  obtain ⟨q,D,e,hrows⟩ := epigraph_rows a c
  apply (hrows x s).mpr
  intro j
  have he : (e j : ℝ) ≤ 0 := by
    have hz : ∃ w, feasible a (fun _ => 0) w ∧ cost c w ≤ 1 := by
      refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun _ => by simp⟩, ?_⟩
      simp [cost, eval]
    simpa [eval] using (hrows (fun _ => 0) 1).mp hz j
  have hi (i : Fin m) :
      eval (D j) (fun k => (a i k : ℝ)) + (e j : ℝ) * (c i : ℝ) ≤ 0 :=
    (hrows _ _).mp (feasible_unit a c i) j
  rcases lt_or_eq_of_le he with hn | hz
  · let p (k : Fin n) := (D j k : ℝ) / (-(e j : ℝ))
    have hsc (y : Fin n → ℝ) : score p y = eval (D j) y / (-(e j : ℝ)) := by
      simp only [p, score, eval, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
    have hp : Dual a c p := by
      intro i
      rw [hsc, div_le_iff₀ (neg_pos.mpr hn)]
      linarith only [hi i]
    have hs := hdual p hp
    rw [hsc, div_le_iff₀ (neg_pos.mpr hn)] at hs
    linarith only [hs]
  · rw [hz, zero_mul, add_zero]
    by_contra! hpos
    let M : ℝ := max 0 ((s + 1 - score p₀ x) / eval (D j) x)
    have hM : 0 ≤ M := le_max_left _ _
    let p (k : Fin n) := p₀ k + M * (D j k : ℝ)
    have hsc (y : Fin n → ℝ) : score p y = score p₀ y + M * eval (D j) y := by
      simp [p, score, eval, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have hp : Dual a c p := by
      intro i
      rw [hsc]
      have hrow := hi i
      rw [hz, zero_mul, add_zero] at hrow
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hM hrow)).trans (h₀ i)
    have hs := hdual p hp
    rw [hsc] at hs
    have hbig := (div_le_iff₀ hpos).mp (le_max_right 0 ((s + 1 - score p₀ x) / eval (D j) x))
    linarith only [hs,hbig]


/-- Whenever the weight system is feasible and a dual point exists, its infimum is attained. -/
theorem attains {m n : ℕ} {a : Fin m → Fin n → ℚ} {c : Fin m → ℚ}
    (p₀ : Fin n → ℝ) (h₀ : Dual a c p₀) (x : Fin n → ℝ)
    (hx : ∃ w, feasible a x w) :
    ∃ w, feasible a x w ∧ ∀ v, feasible a x v → cost c w ≤ cost c v := by
  let T : Set ℝ := {s | ∃ w, feasible a x w ∧ s = cost c w}
  have hne : T.Nonempty := by
    obtain ⟨w,hw⟩ := hx
    exact ⟨cost c w, w,hw,rfl⟩
  have hbd : BddBelow T := ⟨score p₀ x, by
    rintro _ ⟨w,hw,rfl⟩
    exact weak_duality h₀ hw⟩
  obtain ⟨q,D,e,hrows⟩ := epigraph_rows a c
  have hr (j : Fin q) : eval (D j) x + (e j : ℝ) * sInf T ≤ 0 := by
    have he : (e j : ℝ) ≤ 0 := by
      have hz : ∃ w, feasible a (fun _ => 0) w ∧ cost c w ≤ 1 := by
        refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun _ => by simp⟩, ?_⟩
        simp [cost, eval]
      simpa [eval] using (hrows (fun _ => 0) 1).mp hz j
    rcases lt_or_eq_of_le he with hn | hz
    · have hq : eval (D j) x / (-(e j : ℝ)) ≤ sInf T := by
        apply le_csInf hne
        rintro _ ⟨w,hw,rfl⟩
        rw [div_le_iff₀ (neg_pos.mpr hn)]
        linarith only [(hrows x _).mp ⟨w,hw,le_rfl⟩ j]
      rw [div_le_iff₀ (neg_pos.mpr hn)] at hq
      linarith only [hq]
    · obtain ⟨w,hw⟩ := hx
      have h := (hrows x _).mp ⟨w,hw,le_rfl⟩ j
      simpa [hz] using h
  obtain ⟨w,hw,hle⟩ := (hrows x _).mpr hr
  exact ⟨w,hw,fun v hv => hle.trans (csInf_le hbd ⟨v,hv,rfl⟩)⟩

noncomputable def lpValue {m n : ℕ} (a : Fin m → Fin n → ℚ) (c : Fin m → ℚ)
    (x : Fin n → ℝ) : EReal :=
  ⨅ w : Fin m → ℝ, ⨅ _ : feasible a x w, (cost c w : EReal)

theorem value_eq_cost {m n : ℕ} {a : Fin m → Fin n → ℚ} {c : Fin m → ℚ}
    {x : Fin n → ℝ} {w : Fin m → ℝ} (hw : feasible a x w)
    (hopt : ∀ v, feasible a x v → cost c w ≤ cost c v) :
    lpValue a c x = (cost c w : EReal) := by
  apply le_antisymm
  · exact (iInf_le _ w).trans (iInf_le _ hw)
  · exact le_iInf fun v => le_iInf fun hv => EReal.coe_le_coe_iff.mpr (hopt v hv)

theorem value_le_iff {m n : ℕ} {a : Fin m → Fin n → ℚ} {c : Fin m → ℚ}
    (p₀ : Fin n → ℝ) (h₀ : Dual a c p₀) (x : Fin n → ℝ) (s : ℝ) :
    lpValue a c x ≤ (s : EReal) ↔ ∃ w, feasible a x w ∧ cost c w ≤ s := by
  constructor
  · intro hs
    by_cases hx : ∃ w, feasible a x w
    · obtain ⟨w,hw,hmin⟩ := attains p₀ h₀ x hx
      rw [value_eq_cost hw hmin] at hs
      exact ⟨w,hw,EReal.coe_le_coe_iff.mp hs⟩
    · have h : lpValue a c x = ⊤ := top_unique (le_iInf fun w =>
        le_iInf fun hw => (hx ⟨w,hw⟩).elim)
      have hs' : (s : EReal) = ⊤ := top_unique (h ▸ hs)
      exact (EReal.coe_ne_top s hs').elim
  · rintro ⟨w,hw,hle⟩
    exact ((iInf_le _ w).trans (iInf_le _ hw)).trans (EReal.coe_le_coe_iff.mpr hle)

/-- LP support identity, including infeasible arguments (both sides are then positive infinity). -/
theorem value_eq_support {m n : ℕ} {a : Fin m → Fin n → ℚ} {c : Fin m → ℚ}
    (p₀ : Fin n → ℝ) (h₀ : Dual a c p₀) (x : Fin n → ℝ) :
    lpValue a c x = ⨆ p : Fin n → ℝ, ⨆ _ : Dual a c p, (score p x : EReal) := by
  set S : EReal := ⨆ p : Fin n → ℝ, ⨆ _ : Dual a c p, (score p x : EReal) with hS
  have hwk : S ≤ lpValue a c x := by
    rw [hS]
    exact iSup_le fun p => iSup_le fun hp => le_iInf fun w => le_iInf fun hw =>
      EReal.coe_le_coe_iff.mpr (weak_duality hp hw)
  apply le_antisymm _ hwk
  by_cases htop : S = ⊤
  · simp [htop]
  have hle (p : Fin n → ℝ) (hp : Dual a c p) : (score p x : EReal) ≤ S := by
    rw [hS]
    exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  have hbot : S ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (hle p₀ h₀))
  have hreal : ((S.toReal : ℝ) : EReal) = S := EReal.coe_toReal htop hbot
  rw [← hreal, value_le_iff p₀ h₀, epigraph_dual a c p₀ h₀]
  intro p hp
  exact EReal.coe_le_coe_iff.mp (hreal.symm ▸ hle p hp)

end FPTConeLPTail


open scoped BigOperators
namespace FPTConeLPTail
open IntConeFPT
section
variable {d k : ℕ}

def VE (d k : ℕ) : ((Fin d ⊕ Fin k) ⊕ Fin 1) ≃ Fin (d+k+1) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def pack {F : Type} (x : (Fin d → F) × (Fin k → F) × F) (j : Fin (d+k+1)) : F :=
  Sum.elim (Sum.elim x.1 x.2.1) (fun _ => x.2.2) ((VE d k).symm j)

def unpack {F : Type} (f : Fin (d+k+1) → F) : (Fin d → F) × (Fin k → F) × F :=
  (fun i => f (VE d k (.inl (.inl i))), fun i => f (VE d k (.inl (.inr i))),
    f (VE d k (.inr 0)))

theorem pack_unpack {F : Type} (f : Fin (d+k+1) → F) : pack (unpack f) = f := by
  funext j
  obtain ⟨v,rfl⟩ := (VE d k).surjective j
  rcases v with (i|i)|i
  · simp [pack,unpack]
  · simp [pack,unpack]
  · have : i = 0 := Subsingleton.elim _ _
    subst i
    simp [pack,unpack]

theorem unpack_pack {F : Type} (x : (Fin d → F) × (Fin k → F) × F) : unpack (pack x) = x := by
  rcases x with ⟨a,b,m⟩
  simp [pack,unpack]

theorem packed_score (p x : Pt d k) :
    score (pack p) (pack x) = pairing (p.1,p.2.1) (x.1,x.2.1) + p.2.2 * x.2.2 := by
  unfold score
  rw [← (VE d k).sum_comp]
  simp [pack, pairing, Fintype.sum_sum_type]

theorem pack_cast (p : (Fin d → ℚ) × (Fin k → ℚ) × ℚ) :
    (fun j => ((pack p j : ℚ) : ℝ)) = pack (fun i => (p.1 i : ℝ), fun i => (p.2.1 i : ℝ), (p.2.2 : ℝ)) := by
  funext j
  unfold pack
  rcases (VE d k).symm j with (i|i)|i <;> rfl

theorem finite_weight_sum {G : Type} {S : Set G} (hS : S.Finite)
    (ec : S ≃ Fin hS.toFinset.card) (θ : G →₀ ℝ)
    (hθ : (↑θ.support : Set G) ⊆ S)
    {M : Type} [AddCommMonoid M] (f : G → ℝ → M) (hf : ∀ g, f g 0 = 0) :
    θ.sum f = ∑ i, f (ec.symm i).val (θ (ec.symm i).val) := by
  classical
  let _ : Fintype S := hS.fintype
  rw [Finsupp.sum_of_support_subset θ (fun x hx => hS.mem_toFinset.mpr (hθ hx)) f
    (fun g _ => hf g)]
  rw [Finset.sum_subtype _ (fun g => hS.mem_toFinset)]
  exact ((ec.symm).sum_comp (fun g : S => f g (θ g))).symm

noncomputable def weightsToFinsupp {G : Type} {S : Set G} (hS : S.Finite)
    (ec : S ≃ Fin hS.toFinset.card) (w : Fin hS.toFinset.card → ℝ) : G →₀ ℝ := by
  classical
  exact Finsupp.onFinset hS.toFinset (fun g => if h : g ∈ S then w (ec ⟨g,h⟩) else 0)
    (fun g hg => hS.mem_toFinset.mpr (by by_contra h; exact hg (dif_neg h)))

theorem weightsToFinsupp_apply {G : Type} {S : Set G} (hS : S.Finite)
    (ec : S ≃ Fin hS.toFinset.card) (w : Fin hS.toFinset.card → ℝ) (g : S) :
    weightsToFinsupp hS ec w g = w (ec g) := by
  classical
  simp [weightsToFinsupp, g.property]

theorem weightsToFinsupp_zero {G : Type} {S : Set G} (hS : S.Finite)
    (ec : S ≃ Fin hS.toFinset.card) (w : Fin hS.toFinset.card → ℝ) (g : G)
    (hg : g ∉ S) : weightsToFinsupp hS ec w g = 0 := by
  classical
  simp [weightsToFinsupp, hg]

theorem weightsToFinsupp_support {G : Type} {S : Set G} (hS : S.Finite)
    (ec : S ≃ Fin hS.toFinset.card) (w : Fin hS.toFinset.card → ℝ) :
    (↑(weightsToFinsupp hS ec w).support : Set G) ⊆ S := by
  intro g hg
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hg) (weightsToFinsupp_zero hS ec w g hn)

noncomputable def enum {G : Type} {S : Set G} (hS : S.Finite) :
    S ≃ Fin hS.toFinset.card := hS.subtypeEquivToFinset.trans (Finset.equivFin _)

end

section
variable {d k : ℕ}

def realCol (g : Gen d k) : Pt d k := (g.toReal.1, g.toReal.2, 1)
def ratCol (g : Gen d k) (q : Fin k → ℚ) : (Fin d → ℚ) × (Fin k → ℚ) × ℚ :=
  (fun j => (g.1 j : ℚ), q, 1)

theorem ratCol_cast (g : Gen d k) {q : Fin k → ℚ}
    (hq : g.2 = fun j => (q j : ℝ)) :
    (fun j => ((pack (ratCol g q) j : ℚ) : ℝ)) = pack (realCol g) := by
  rw [pack_cast]
  simp [ratCol, realCol, Gen.toReal, hq]

theorem isFracRep_finite_coordinates {S : Set (Gen d k)} (hS : S.Finite)
    (ec : S ≃ Fin hS.toFinset.card) (ξ : Pt d k) (θ : Gen d k →₀ ℝ)
    (hs : (↑θ.support : Set (Gen d k)) ⊆ S) :
    IsFracRep S θ ξ ↔
      (∀ i, 0 ≤ θ (ec.symm i : Gen d k)) ∧
      ∀ j, (∑ i, pack (realCol (ec.symm i : Gen d k)) j * θ (ec.symm i : Gen d k)) =
        pack ξ j := by
  have hag := finite_weight_sum hS ec θ hs (fun g c => c • g.toReal) (by simp)
  have hct := finite_weight_sum hS ec θ hs (fun _ c => c) (by simp)
  unfold IsFracRep
  rw [hag, hct]
  have hcoords :
      ((∑ i, θ (ec.symm i : Gen d k) • (ec.symm i : Gen d k).toReal) = (ξ.1, ξ.2.1) ∧
       (∑ i, θ (ec.symm i : Gen d k)) = ξ.2.2) ↔
      (∀ j, (∑ i, pack (realCol (ec.symm i : Gen d k)) j * θ (ec.symm i : Gen d k)) = pack ξ j) := by
    have Hx (j : Fin d) :=
      show (∑ i, pack (realCol (ec.symm i : Gen d k)) (VE d k (.inl (.inl j))) *
        θ (ec.symm i : Gen d k)) =
        (∑ i, θ (ec.symm i : Gen d k) • (ec.symm i : Gen d k).toReal).1 j from by
      simp [pack, realCol, Prod.fst_sum, Finset.sum_apply, mul_comm]
    have Hy (j : Fin k) :=
      show (∑ i, pack (realCol (ec.symm i : Gen d k)) (VE d k (.inl (.inr j))) *
        θ (ec.symm i : Gen d k)) =
        (∑ i, θ (ec.symm i : Gen d k) • (ec.symm i : Gen d k).toReal).2 j from by
      simp [pack, realCol, Prod.snd_sum, Finset.sum_apply, mul_comm]
    have Hz (j : Fin 1) :
        (∑ i, pack (realCol (ec.symm i : Gen d k)) (VE d k (.inr j)) *
        θ (ec.symm i : Gen d k)) = ∑ i, θ (ec.symm i : Gen d k) := by
      simp [pack, realCol]
    constructor
    · rintro ⟨ha,hc⟩ j
      obtain ⟨v,rfl⟩ := (VE d k).surjective j
      rcases v with (i|i)|i
      · rw [Hx, ha]; simp [pack]
      · rw [Hy, ha]; simp [pack]
      · rw [Hz, hc]; simp [pack]
    · intro he
      refine ⟨Prod.ext (funext fun j => ?_) (funext fun j => ?_), ?_⟩
      · rw [← Hx]; exact he (VE d k (.inl (.inl j))) |>.trans (by simp [pack])
      · rw [← Hy]; exact he (VE d k (.inl (.inr j))) |>.trans (by simp [pack])
      · rw [← Hz (0 : Fin 1)]; exact he (VE d k (.inr 0)) |>.trans (by simp [pack])
  constructor
  · rintro ⟨_, hn, hx, hz⟩
    exact ⟨fun i => hn _, hcoords.mp ⟨hx,hz⟩⟩
  · rintro ⟨hn, hc⟩
    obtain ⟨hx,hz⟩ := hcoords.mpr hc
    refine ⟨hs, fun g => ?_, hx, hz⟩
    by_cases hg : g ∈ S
    · simpa using hn (ec ⟨g,hg⟩)
    · exact le_of_eq (by
        symm
        apply Finsupp.notMem_support_iff.mp
        exact fun hh => hg (hs hh))

end

noncomputable def ratCost (I : Instance) (t : Fin I.τ) (x : Fin I.d → ℤ) : ℚ :=
  ∑ j : Fin (monomials I.d (I.deg t)).length,
    I.coeff t j * ∏ i, (x i : ℚ) ^ ((monomials I.d (I.deg t)).get j i)

theorem ratCost_cast (I : Instance) (t : Fin I.τ) (x : Fin I.d → ℤ) :
    (ratCost I t x : ℝ) = I.f t (fun j => (x j : ℝ)) := by
  unfold ratCost Instance.f
  push_cast
  rfl

set_option maxHeartbeats 1000000 in
/-- Clauses 5–7 of the card and the attainment component of clause 4 for the
actual residue definitions, conditional only on finite rational vertices. -/
theorem residue_lp_tail (I : Instance) (t : Fin I.τ) (r : Residue I.d)
    (hS : (I.Vr t r).Finite)
    (hq : ∀ g ∈ I.Vr t r, ∃ q : Fin I.k → ℚ, g.2 = (fun j => (q j : ℝ))) :
    (∀ ξ, (∃ θ, IsFracRep (I.Vr t r) θ ξ) →
      ∃ θ, IsFracRep (I.Vr t r) θ ξ ∧ ((fracCost (I.f t) θ : ℝ) : EReal) = I.Phi t r ξ) ∧
    (I.Dr t r).Nonempty ∧
    (∀ ξ : Pt I.d I.k, I.Phi t r ξ =
      ⨆ ab ∈ I.Dr t r, ((pairing ab.1 (ξ.1, ξ.2.1) + ab.2 * ξ.2.2 : ℝ) : EReal)) ∧
    ∃ (m : ℕ) (α : Fin m → (Fin I.d → ℚ) × (Fin I.k → ℚ)) (β η c : Fin m → ℚ),
      ∀ (ξ : Pt I.d I.k) (s : ℝ), I.Phi t r ξ ≤ (s : EReal) ↔
        ∀ i, pairing (ratPair (α i).1 (α i).2) (ξ.1, ξ.2.1) + (β i : ℝ) * ξ.2.2 + (η i : ℝ) * s
          ≤ (c i : ℝ) := by
  classical
  let S := I.Vr t r
  let ec := enum hS
  let g (i : Fin hS.toFinset.card) : S := ec.symm i
  let q (i : Fin hS.toFinset.card) := (hq (g i) (g i).property).choose
  let a (i : Fin hS.toFinset.card) := pack (ratCol (g i).val (q i))
  let c (i : Fin hS.toFinset.card) := ratCost I t (g i).val.1
  have ha (i : Fin hS.toFinset.card) :
      (fun j => (a i j : ℝ)) = pack (realCol (g i).val) :=
    ratCol_cast _ (hq (g i) (g i).property).choose_spec
  have hc (i : Fin hS.toFinset.card) : (c i : ℝ) = I.f t (fun j => ((g i).val.1 j : ℝ)) :=
    ratCost_cast I t _
  have hw (ξ : Pt I.d I.k) (θ : Gen I.d I.k →₀ ℝ)
      (hs : (↑θ.support : Set (Gen I.d I.k)) ⊆ S) :
      IsFracRep S θ ξ ↔ feasible a (pack ξ) (fun i => θ (g i)) := by
    change IsFracRep S θ ξ ↔ (∀ i, 0 ≤ θ (g i)) ∧
      ∀ j, (∑ i, (a i j : ℝ) * θ (g i)) = pack ξ j
    rw [isFracRep_finite_coordinates hS ec ξ θ hs]
    have HH (j : Fin (I.d+I.k+1)) :
        (∑ i, pack (realCol (g i).val) j * θ (g i)) =
          ∑ i, (a i j : ℝ) * θ (g i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [congrFun (ha i) j]
    change ((∀ i, 0 ≤ θ (g i)) ∧
      ∀ j, (∑ i, pack (realCol (g i).val) j * θ (g i)) = pack ξ j) ↔ _
    simp only [HH]
  have hcost (θ : Gen I.d I.k →₀ ℝ) (hs : (↑θ.support : Set (Gen I.d I.k)) ⊆ S) :
      fracCost (I.f t) θ = cost c (fun i => θ (g i)) := by
    rw [fracCost, finite_weight_sum hS ec θ hs _ (by simp)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show (c i : ℝ) * θ (g i) = θ (g i) * I.f t (fun j => ((g i).val.1 j : ℝ)) by
      rw [hc, mul_comm]]
  have hback (ξ : Pt I.d I.k) (w : Fin hS.toFinset.card → ℝ)
      (hf : feasible a (pack ξ) w) :
      ∃ θ, IsFracRep S θ ξ ∧ fracCost (I.f t) θ = cost c w := by
    let θ := weightsToFinsupp hS ec w
    have hs := weightsToFinsupp_support hS ec w
    have hθ : (fun i => θ (g i)) = w := by
      funext i
      rw [weightsToFinsupp_apply hS ec w (g i)]
      simp [g]
    refine ⟨θ, (hw ξ θ hs).mpr (hθ.symm ▸ hf), ?_⟩
    rw [hcost θ hs, hθ]
  have hval (ξ : Pt I.d I.k) : I.Phi t r ξ = lpValue a c (pack ξ) := by
    unfold Instance.Phi lpValue
    apply le_antisymm
    · refine le_iInf fun w => le_iInf fun hf => ?_
      obtain ⟨θ,hfθ,hcθ⟩ := hback ξ w hf
      rw [← hcθ]
      exact (iInf_le _ θ).trans (iInf_le _ (show θ ∈ {θ | IsFracRep S θ ξ} from hfθ))
    · refine le_iInf fun θ => le_iInf fun hθ => ?_
      have ht : IsFracRep S θ ξ := hθ
      rw [hcost θ ht.1]
      exact (iInf_le _ (fun i => θ (g i))).trans (iInf_le _ ((hw ξ θ ht.1).mp ht))
  have hd (p : Pt I.d I.k) : Dual a c (pack p) ↔ ((p.1,p.2.1),p.2.2) ∈ I.Dr t r := by
    constructor
    · intro h v hv
      have hh := h (ec ⟨v,hv⟩)
      rw [ha, packed_score, hc] at hh
      simpa [g, realCol] using hh
    · intro h i
      rw [ha, packed_score, hc]
      simpa [realCol] using h (g i) (g i).property
  obtain ⟨p₀,h₀⟩ := dual_nonempty a c (VE I.d I.k (.inr 0)) (by
    intro i; simp [a, pack, ratCol])
  refine ⟨?_, ⟨(((unpack p₀).1,(unpack p₀).2.1),(unpack p₀).2.2),
    (hd (unpack p₀)).mp (by simpa [pack_unpack] using h₀)⟩, ?_, ?_⟩
  · rintro ξ ⟨θ, hθ⟩
    obtain ⟨w,hfeas,hopt⟩ := attains p₀ h₀ (pack ξ) ⟨_,(hw ξ θ hθ.1).mp hθ⟩
    obtain ⟨θ',hθ',hcost'⟩ := hback ξ w hfeas
    exact ⟨θ',hθ',by rw [hcost', hval, value_eq_cost hfeas hopt]⟩
  · intro ξ
    rw [hval, value_eq_support p₀ h₀]
    apply le_antisymm
    · refine iSup_le fun p => iSup_le fun hp => ?_
      have h := (hd (unpack p)).mp (by simpa [pack_unpack] using hp)
      have hscore := packed_score (unpack p) ξ
      rw [pack_unpack] at hscore
      rw [hscore]
      exact le_iSup_of_le _ (le_iSup_of_le h le_rfl)
    · refine iSup_le fun ab => iSup_le fun hab' => ?_
      let p : Pt I.d I.k := (ab.1.1,ab.1.2,ab.2)
      have h := (hd p).mpr hab'
      rw [← packed_score p ξ]
      exact le_iSup_of_le _ (le_iSup_of_le h le_rfl)
  · obtain ⟨m,D,e,he⟩ := epigraph_rows a c
    refine ⟨m, fun i => ((unpack (D i)).1,(unpack (D i)).2.1),
      fun i => (unpack (D i)).2.2, e, fun _ => 0, fun ξ s => ?_⟩
    rw [hval, value_le_iff p₀ h₀, he]
    have hh (i : Fin m) : eval (D i) (pack ξ) =
        pairing (ratPair (unpack (D i)).1 (unpack (D i)).2.1) (ξ.1,ξ.2.1) +
          ((unpack (D i)).2.2 : ℝ) * ξ.2.2 := by
      let z := unpack (D i)
      change score (fun j => (D i j : ℝ)) (pack ξ) = _
      have hz := pack_cast z
      rw [show pack z = D i from pack_unpack (D i)] at hz
      rw [hz, packed_score]
      rfl
    simp only [hh, Rat.cast_zero]

end FPTConeLPTail


open scoped BigOperators
open OnlineCRS.Combine
namespace FPTConeLPAssembly
open IntConeFPT

private def pairingAdd {d k : ℕ} (a : (Fin d → ℝ) × (Fin k → ℝ)) :
    ((Fin d → ℝ) × (Fin k → ℝ)) →+ ℝ where
  toFun := pairing a
  map_zero' := by simp [pairing]
  map_add' x y := by
    simp [pairing, mul_add, Finset.sum_add_distrib]
    ring

private theorem pairing_smul {d k : ℕ} (a x : (Fin d → ℝ) × (Fin k → ℝ)) (r : ℝ) :
    pairing a (r • x) = r * pairing a x := by
  simp [pairing, Finset.mul_sum, mul_add, mul_left_comm]

private theorem dual_le_generator (I : Instance) (t : Fin I.τ) (r : Residue I.d)
    (hgen : ∀ g ∈ I.Sr t r,
      g.toReal ∈ convexHull ℝ (Gen.toReal '' {v | v ∈ I.Vr t r ∧ v.1 = g.1}))
    (ab : ((Fin I.d → ℝ) × (Fin I.k → ℝ)) × ℝ) (hab : ab ∈ I.Dr t r)
    (g : Gen I.d I.k) (hg : g ∈ I.Sr t r) :
    pairing ab.1 g.toReal + ab.2 ≤ I.f t (fun j => (g.1 j : ℝ)) := by
  classical
  obtain ⟨J, _, w, v, hw, hmass, hv, hsum⟩ :=
    mem_convexHull_iff_exists_fintype.mp (hgen g hg)
  have hlocal (i : J) : pairing ab.1 (v i) + ab.2 ≤ I.f t (fun j => (g.1 j : ℝ)) := by
    obtain ⟨z, ⟨hz,he⟩, hzv⟩ := hv i
    simpa only [he,hzv] using hab z hz
  have hpair : pairing ab.1 g.toReal = ∑ i, w i * pairing ab.1 (v i) := by
    rw [← hsum]
    change pairingAdd ab.1 _ = _
    rw [map_sum]
    simp only [pairingAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pairing_smul]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hlocal i) (hw i)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul] at h
  simpa only [hpair] using h

private theorem dual_le_cost (I : Instance) (t : Fin I.τ) (r : Residue I.d)
    (hgen : ∀ g ∈ I.Sr t r,
      g.toReal ∈ convexHull ℝ (Gen.toReal '' {v | v ∈ I.Vr t r ∧ v.1 = g.1}))
    (ab : ((Fin I.d → ℝ) × (Fin I.k → ℝ)) × ℝ) (hab : ab ∈ I.Dr t r)
    (ξ : Pt I.d I.k) (θ : Gen I.d I.k →₀ ℝ) (hθ : IsFracRep (I.Sr t r) θ ξ) :
    pairing ab.1 (ξ.1, ξ.2.1) + ab.2 * ξ.2.2 ≤ fracCost (I.f t) θ := by
  have hpair : pairing ab.1 (ξ.1,ξ.2.1) =
      ∑ g ∈ θ.support, θ g * pairing ab.1 g.toReal := by
    rw [← hθ.2.2.1]
    change pairingAdd ab.1 (∑ g ∈ θ.support, θ g • g.toReal) = _
    rw [map_sum]
    simp only [pairingAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pairing_smul]
  have h := Finset.sum_le_sum (s := θ.support) fun g hg =>
    mul_le_mul_of_nonneg_left (dual_le_generator I t r hgen ab hab g (hθ.1 hg)) (hθ.2.1 g)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at h
  rw [hpair, ← hθ.2.2.2, mul_comm ab.2]
  exact h

private theorem vertex_rep_on_cone (I : Instance) (t : Fin I.τ) (r : Residue I.d)
    (hPr : I.Pr t r = convexHull ℝ (Gen.toReal '' I.Vr t r))
    (ξ : Pt I.d I.k) (hξ : ξ ∈ I.Cr t r) :
    ∃ θ, IsFracRep (I.Vr t r) θ ξ := by
  classical
  rcases hξ with he | ⟨hn,hc⟩
  · have hz : ξ = 0 := Set.mem_singleton_iff.mp he
    subst ξ
    exact ⟨0, by simp [IsFracRep, Prod.zero_eq_mk]⟩
  rw [hPr] at hc
  obtain ⟨J, _, w, v, hw, hmass, hv, hsum⟩ :=
    mem_convexHull_iff_exists_fintype.mp hc
  choose g hg hge using hv
  let θ : Gen I.d I.k →₀ ℝ := ∑ i, Finsupp.single (g i) (ξ.2.2 * w i)
  have hsum' (i : J) : (g i).toReal = v i := hge i
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · intro u hu
    by_contra hnot
    have hne (i : J) : g i ≠ u := fun h => hnot (h ▸ hg i)
    apply Finsupp.mem_support_iff.mp hu
    simp [θ, Finsupp.finsetSum_apply, hne]
  · intro u
    rw [show θ u = ∑ i, Finsupp.single (g i) (ξ.2.2 * w i) u by
      simp [θ, Finsupp.finsetSum_apply]]
    apply Finset.sum_nonneg
    intro i hi
    simp only [Finsupp.single_apply]
    split
    · exact mul_nonneg hn.le (hw i)
    · exact le_rfl
  · have hh : θ.sum (fun u c => c • u.toReal) =
        ∑ i, (ξ.2.2 * w i) • (g i).toReal := by
      unfold θ
      rw [← Finsupp.sum_finsetSum_index (h := fun (u : Gen I.d I.k) (c : ℝ) => c • u.toReal)
        (by simp) (by simp [add_smul])]
      apply Finset.sum_congr rfl
      intro i hi
      exact Finsupp.sum_single_index (by simp)
    rw [hh]
    simp_rw [hsum', mul_smul]
    rw [← Finset.smul_sum, hsum]
    simp [smul_smul, hn.ne']
  · unfold θ
    rw [← Finsupp.sum_finsetSum_index (h := fun (_ : Gen I.d I.k) (c : ℝ) => c)
      (by simp) (by simp)]
    calc
      _ = ∑ i, ξ.2.2 * w i := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finsupp.sum_single_index (by simp)
      _ = ξ.2.2 := by rw [← Finset.mul_sum, hmass, mul_one]

theorem clause4 (I : Instance) (t : Fin I.τ) (r : Residue I.d)
    (hS : (I.Vr t r).Finite)
    (hq : ∀ g ∈ I.Vr t r, ∃ q : Fin I.k → ℚ, g.2 = (fun j => (q j : ℝ)))
    (hgen : ∀ g ∈ I.Sr t r,
      g.toReal ∈ convexHull ℝ (Gen.toReal '' {v | v ∈ I.Vr t r ∧ v.1 = g.1}))
    (hPr : I.Pr t r = convexHull ℝ (Gen.toReal '' I.Vr t r)) :
    ∀ ξ ∈ I.Cr t r,
      (⨅ θ ∈ {θ | IsFracRep (I.Sr t r) θ ξ}, ((fracCost (I.f t) θ : ℝ) : EReal)) = I.Phi t r ξ ∧
      ∃ θ, IsFracRep (I.Vr t r) θ ξ ∧ ((fracCost (I.f t) θ : ℝ) : EReal) = I.Phi t r ξ := by
  obtain ⟨hatt,_,hdual,_⟩ := FPTConeLPTail.residue_lp_tail I t r hS hq
  intro ξ hξ
  obtain ⟨θ,hθ,hcost⟩ := hatt ξ (vertex_rep_on_cone I t r hPr ξ hξ)
  refine ⟨?_, θ,hθ,hcost⟩
  apply le_antisymm
  · rw [← hcost]
    have hs : IsFracRep (I.Sr t r) θ ξ :=
      ⟨fun g hg => (hθ.1 hg).1, hθ.2⟩
    exact (iInf_le _ θ).trans (iInf_le _ (show θ ∈ {θ | IsFracRep (I.Sr t r) θ ξ} from hs))
  · rw [hdual]
    exact le_iInf fun ψ => le_iInf fun hψ => iSup_le fun ab => iSup_le fun hab =>
      EReal.coe_le_coe_iff.mpr (dual_le_cost I t r hgen ab hab ξ ψ hψ)

end FPTConeLPAssembly

namespace IntConeFPT

theorem section_3_fractional_cost :
    ∃ C : ℕ, ∀ I : Instance, I.Valid → ∀ (t : Fin I.τ) (r : Residue I.d),
    (I.Vr t r).Finite ∧
    (∀ g ∈ I.Vr t r, ∃ q : Fin I.k → ℚ, g.2 = (fun j => (q j : ℝ)) ∧
      (encGen g.1 q).length ≤ (encInstance I).length ^ C) ∧
    (∀ g ∈ I.Sr t r,
      g.toReal ∈ convexHull ℝ (Gen.toReal '' {v | v ∈ I.Vr t r ∧ v.1 = g.1})) ∧
    I.Pr t r = convexHull ℝ (Gen.toReal '' I.Vr t r) ∧
    (∀ ξ ∈ I.Cr t r,
      (⨅ θ ∈ {θ | IsFracRep (I.Sr t r) θ ξ}, ((fracCost (I.f t) θ : ℝ) : EReal)) = I.Phi t r ξ ∧
      ∃ θ, IsFracRep (I.Vr t r) θ ξ ∧ ((fracCost (I.f t) θ : ℝ) : EReal) = I.Phi t r ξ) ∧
    (I.Dr t r).Nonempty ∧
    (∀ ξ : Pt I.d I.k, I.Phi t r ξ =
      ⨆ ab ∈ I.Dr t r, ((pairing ab.1 (ξ.1, ξ.2.1) + ab.2 * ξ.2.2 : ℝ) : EReal)) ∧
    ∃ (m : ℕ) (α : Fin m → (Fin I.d → ℚ) × (Fin I.k → ℚ)) (β η c : Fin m → ℚ),
      ∀ (ξ : Pt I.d I.k) (s : ℝ), I.Phi t r ξ ≤ (s : EReal) ↔
        ∀ i, pairing (ratPair (α i).1 (α i).2) (ξ.1, ξ.2.1) + (β i : ℝ) * ξ.2.2 + (η i : ℝ) * s
          ≤ (c i : ℝ) := by
  obtain ⟨C, hC⟩ := FPTConeCramer.vr_finite_polynomial_encoding
  refine ⟨C, fun I hI t r => ?_⟩
  obtain ⟨hS, hlen⟩ := hC I hI t r
  have hq (g : Gen I.d I.k) (hg : g ∈ I.Vr t r) :
      ∃ q : Fin I.k → ℚ, g.2 = (fun j => (q j : ℝ)) := by
    obtain ⟨q,hq,_⟩ := hlen g hg
    exact ⟨q,hq⟩
  have hgen := FPTConeCramer.sr_in_hull_same_integer I hI t r
  have hPr := FPTConeCramer.pr_eq_hull_vertices I hI t r
  obtain ⟨_,hD,hd,he⟩ := FPTConeLPTail.residue_lp_tail I t r hS hq
  exact ⟨hS, hlen, hgen, hPr, FPTConeLPAssembly.clause4 I t r hS hq hgen hPr, hD,hd,he⟩

end IntConeFPT
namespace IntConeFPT
theorem _root_.solution :
    ∃ C : ℕ, ∀ I : Instance, I.Valid → ∀ (t : Fin I.τ) (r : Residue I.d),
    (I.Vr t r).Finite ∧
    (∀ g ∈ I.Vr t r, ∃ q : Fin I.k → ℚ, g.2 = (fun j => (q j : ℝ)) ∧
      (encGen g.1 q).length ≤ (encInstance I).length ^ C) ∧
    (∀ g ∈ I.Sr t r,
      g.toReal ∈ convexHull ℝ (Gen.toReal '' {v | v ∈ I.Vr t r ∧ v.1 = g.1})) ∧
    I.Pr t r = convexHull ℝ (Gen.toReal '' I.Vr t r) ∧
    (∀ ξ ∈ I.Cr t r,
      (⨅ θ ∈ {θ | IsFracRep (I.Sr t r) θ ξ}, ((fracCost (I.f t) θ : ℝ) : EReal)) = I.Phi t r ξ ∧
      ∃ θ, IsFracRep (I.Vr t r) θ ξ ∧ ((fracCost (I.f t) θ : ℝ) : EReal) = I.Phi t r ξ) ∧
    (I.Dr t r).Nonempty ∧
    (∀ ξ : Pt I.d I.k, I.Phi t r ξ =
      ⨆ ab ∈ I.Dr t r, ((pairing ab.1 (ξ.1, ξ.2.1) + ab.2 * ξ.2.2 : ℝ) : EReal)) ∧
    ∃ (m : ℕ) (α : Fin m → (Fin I.d → ℚ) × (Fin I.k → ℚ)) (β η c : Fin m → ℚ),
      ∀ (ξ : Pt I.d I.k) (s : ℝ), I.Phi t r ξ ≤ (s : EReal) ↔
        ∀ i, pairing (ratPair (α i).1 (α i).2) (ξ.1, ξ.2.1) + (β i : ℝ) * ξ.2.2 + (η i : ℝ) * s
          ≤ (c i : ℝ) := section_3_fractional_cost
end IntConeFPT
