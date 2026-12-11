-- Prove2me | Definitions.hex_27.hex_68.Def_SQChunk037
-- name    : SQChunk037
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:26:27.570241+00:00
-- url     : https://prove2.me/theorems/276809c5-65f7-5196-ba41-69d79633e81a
-- title:
--   SquareExp chunk 037
-- statement:
--   SquareExp chunk 037, the multiplicative fixed-point, states, character and spectrum-comparison block: fixed-point and state constructions for the tensor-spectrum multiplicative theory together with comparison and constrained-spectrum estimates and the tensor prices consequences, following the established staged handoff under handoffs/squareexp. Formalization note: staged handoff, sandbox lake build OK wall 10.1s; the chunk imports its declared predecessors Def_SQChunk004/010/028/032/033/036.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/squareexp/chunk_37.lean (gate run116).

import Definitions.hex_f8.hex_fa.Def_SQChunk004
import Definitions.hex_30.hex_5d.Def_SQChunk010
import Definitions.hex_53.hex_6b.Def_SQChunk028
import Definitions.hex_e6.hex_bf.Def_SQChunk032
import Definitions.hex_df.hex_a8.Def_SQChunk033
import Definitions.hex_ac.hex_ce.Def_SQChunk036
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.NNReal.Defs
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.TensorSpectrum.Multiplicative.FixedPoint -/
/-!
# A compact convex fixed-point theorem for normalized multiplication

This proves the particular fixed-point theorem needed in Appendix A.2 directly.
Finite geometric averages supply approximate eigenstates; compactness of the
whole state set supplies an exact eigenstate. No general Schauder theorem or
fixed-point premise is assumed.
-/

namespace OAI.LinearAlgebra.TensorSpectrum

open Set

variable {S : Type*} [CommMonoidWithZero S]

/-- A nonempty compact convex set of normalized positive functions, preserved by
normalized multiplication, contains a fixed point of that map. -/
theorem projective_fixedPoint_of_compact_convex
    (K : Set (S → ℝ)) (z : S) (B : S → ℝ)
    (hK : K.Nonempty) (hcompact : IsCompact K) (hconvex : Convex ℝ K)
    (hunit : ∀ f ∈ K, f 1 = 1)
    (hbound : ∀ f ∈ K, ∀ x, 0 ≤ f x ∧ f x ≤ B x)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K) :
    ∃ f ∈ K, projective z f = f := by
  obtain ⟨f₀, hf₀⟩ := hK
  have hunit₀ : f₀ 1 = 1 := hunit f₀ hf₀
  have hB : ∀ x, 0 ≤ B x := fun x => (hbound f₀ hf₀ x).1.trans (hbound f₀ hf₀ x).2
  have hM : 1 ≤ B z := (hlower f₀ hf₀).trans (hbound f₀ hf₀ z).2
  have ha : ∀ n, 1 ≤ projectiveMass z f₀ n :=
    projectiveMass_one_le K z f₀ hf₀ hunit₀ hlower hinvariant
  have haM : ∀ n, projectiveMass z f₀ n ≤ (B z) ^ n :=
    projectiveMass_le_pow K z f₀ hf₀ hunit₀ hlower hinvariant (B z)
      (fun f hf => (hbound f hf z).2)
  have ho : ∀ n, projectiveOrbit z f₀ n ∈ K :=
    projectiveOrbit_mem K z f₀ hf₀ hinvariant
  have hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0 := fun n =>
    (zero_lt_one.trans_le (hlower _ (ho n))).ne'
  obtain ⟨r, hr1, hrM, hweights⟩ :=
    MultiplicativeGrowth.exists_approximate_weights (projectiveMass z f₀) (B z)
      ha hM haM
  have happrox : ∀ ε : ℝ, 0 < ε →
      ∃ f ∈ K, ∀ x, |f (z * x) - r * f x| ≤ ε * B x := by
    intro ε hε
    let η : ℝ := ε / (2 * B z + 1)
    have hden : 0 < 2 * B z + 1 := by linarith
    have hη : 0 < η := div_pos hε hden
    have hηeq : (2 * B z + 1) * η = ε := by
      dsimp [η]
      field_simp [hden.ne']
    obtain ⟨s, n, hs, hsr, hclose, hlarge, hterminal⟩ := hweights η hη (1 / η)
    let A : ℝ := MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n
    have hA : 0 < A :=
      projective_weightedSum_pos K z f₀ hf₀ hunit₀ hlower hinvariant s hs n
    let q : ℝ := projectiveMass z f₀ (n + 1) / s ^ (n + 1) / A
    let d : ℝ := 1 / A
    have hq0 : 0 ≤ q :=
      div_nonneg (div_nonneg (zero_le_one.trans (ha (n + 1))) (pow_nonneg hs.le _)) hA.le
    have hqη : q ≤ η := ((div_lt_iff₀ hA).mpr hterminal).le
    have hd0 : 0 ≤ d := div_nonneg zero_le_one hA.le
    have hdη : d ≤ η := by
      apply (div_le_iff₀ hA).mpr
      have h := (div_lt_iff₀ hη).mp hlarge
      nlinarith
    let f := projectiveAverage z f₀ s n
    have hf : f ∈ K := projectiveAverage_mem K hconvex z f₀ hf₀ hunit₀ hlower
      hinvariant s hs n
    refine ⟨f, hf, ?_⟩
    intro x
    have hres : f (z * x) - s * f x =
        s * (q * projectiveOrbit z f₀ (n + 1) x - d * f₀ x) := by
      calc
        f (z * x) - s * f x =
            s * (q * projectiveOrbit z f₀ (n + 1) x - f₀ x / A) :=
          projectiveAverage_residual z f₀ hunit₀ hz s hs n x
        _ = s * (q * projectiveOrbit z f₀ (n + 1) x - d * f₀ x) := by
          dsimp [d]
          ring
    have herr := projective_residual_error_bound
      (f (z * x)) (f x) (projectiveOrbit z f₀ (n + 1) x) (f₀ x)
      q d s r (B z) (B x) η (hbound f hf x)
      (hbound _ (ho (n + 1)) x) (hbound f₀ hf₀ x)
      ⟨hq0, hqη⟩ ⟨hd0, hdη⟩ ⟨hs.le, hsr.le.trans hrM⟩
      ⟨sub_nonneg.mpr hsr.le, hclose.le⟩ hres
    calc
      |f (z * x) - r * f x| ≤ (2 * B z + 1) * η * B x := herr
      _ = ε * B x := by rw [hηeq]
  obtain ⟨f, hf, heigen⟩ := eigenstate_of_approximate K z r B hB hcompact happrox
  refine ⟨f, hf, ?_⟩
  exact (projective_fixed_iff z f (zero_lt_one.trans_le (hlower f hf)).ne').mpr
    (eigenSlice_mem_multiplicativeSet z r f heigen (hunit f hf))

end OAI.LinearAlgebra.TensorSpectrum

/-! unit 1: OAI.LinearAlgebra.TensorSpectrum.Multiplicative.States -/
/-!
# State preservation by normalized multiplication

The order hypotheses here are the concrete tensor restriction properties. In
particular the lower bound on nonzero tensors proves the denominator is positive;
it is not a separate premise about a proposed character.
-/

namespace OAI.LinearAlgebra.TensorSpectrum

open Set

variable {S : Type*} [CommSemiring S] [PartialOrder S]

theorem state_one_le {T : S} {k : ℕ} {f : S → ℝ}
    (hf : f ∈ stateSet T k) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {z : S} (hz : z ≠ 0) : 1 ≤ f z := by
  simpa only [hf.2.1] using hf.2.2.2.1 (hunit z hz)

theorem state_pos {T : S} {k : ℕ} {f : S → ℝ}
    (hf : f ∈ stateSet T k) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {z : S} (hz : z ≠ 0) : 0 < f z :=
  lt_of_lt_of_le zero_lt_one (state_one_le hf hunit hz)

/-- Every projective map preserves all five defining state conditions, including
the detecting inequalities for every tensor. -/
theorem projective_mem_stateSet {T : S} {k : ℕ} {f : S → ℝ}
    (hf : f ∈ stateSet T k) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmul : ∀ z : S, Monotone (fun x : S => z * x))
    {z : S} (hz : z ≠ 0) : projective z f ∈ stateSet T k := by
  have hpos : 0 < f z := state_pos hf hunit hz
  refine ⟨projective_zero z f hf.1, projective_one z f hpos.ne', ?_, ?_, ?_⟩
  · intro x y
    change f (z * (x + y)) / f z = f (z * x) / f z + f (z * y) / f z
    rw [mul_add, hf.2.2.1, add_div]
  · intro x y hxy
    exact div_le_div_of_nonneg_right (hf.2.2.2.1 (hmul z hxy)) hpos.le
  · intro s
    change (k : ℝ) * (f (z * s) / f z) ≤ f (z * (T * s)) / f z
    rw [show z * (T * s) = T * (z * s) by ac_rfl, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hf.2.2.2.2 (z * s)) hpos.le

theorem projective_mapsTo_stateSet (T : S) (k : ℕ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmul : ∀ z : S, Monotone (fun x : S => z * x))
    {z : S} (hz : z ≠ 0) :
    MapsTo (projective z) (stateSet T k) (stateSet T k) :=
  fun _ hf => projective_mem_stateSet hf hunit hmul hz

theorem projective_continuousOn_stateSet (T : S) (k : ℕ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {z : S} (hz : z ≠ 0) : ContinuousOn (projective z) (stateSet T k) :=
  continuousOn_projective z (stateSet T k) fun _ hf => (state_pos hf hunit hz).ne'

/-- A simultaneous fixed point of the actual state maps is a monotone semiring
character, and the detection inequality at the unit yields its required value. -/
theorem character_of_common_fixedPoint (T : S) (k : ℕ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (f : S → ℝ) (hf : f ∈ stateSet T k)
    (hfixed : ∀ z : S, z ≠ 0 → projective z f = f) :
    ∃ χ : S →+* ℝ, Monotone χ ∧ (k : ℝ) ≤ χ T ∧ ∀ x, χ x = f x := by
  have hmul : ∀ x y : S, f (x * y) = f x * f y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx, hf.1]
    · exact (projective_fixed_iff x f (state_pos hf hunit hx).ne').mp (hfixed x hx) y
  let χ : S →+* ℝ :=
    { toFun := f
      map_zero' := hf.1
      map_one' := hf.2.1
      map_add' := hf.2.2.1
      map_mul' := hmul }
  refine ⟨χ, hf.2.2.2.1, ?_, fun _ => rfl⟩
  change (k : ℝ) ≤ f T
  simpa only [mul_one, hf.2.1] using hf.2.2.2.2 1

end OAI.LinearAlgebra.TensorSpectrum

/-! unit 2: OAI.LinearAlgebra.TensorSpectrum.Multiplicative.Character -/
/-!
# Multiplicativity of a compact convex tensor-state space

This is Appendix A.2, including the single-map fixed-point existence step.
The projective fixed-point result is proved by finite weighted orbit averages,
so no Schauder theorem is postulated. Nonemptiness of the additive state space
is the explicit Appendix A.1 input; no multiplicative state is an input.
-/

namespace OAI.LinearAlgebra.TensorSpectrum

open Set
open scoped NNReal

section Monoid

variable {S : Type*} [CommMonoidWithZero S]

theorem multiplicative_point_of_compact_convex
    (K : Set (S → ℝ)) (B : S → ℝ)
    (hK : K.Nonempty) (hcompact : IsCompact K) (hconvex : Convex ℝ K)
    (hzero : ∀ f ∈ K, f 0 = 0) (hunit : ∀ f ∈ K, f 1 = 1)
    (hbound : ∀ f ∈ K, ∀ x, 0 ≤ f x ∧ f x ≤ B x)
    (hlower : ∀ f ∈ K, ∀ z : S, z ≠ 0 → 1 ≤ f z)
    (hinvariant : ∀ z : S, z ≠ 0 → MapsTo (projective z) K K) :
    ∃ f ∈ K, ∀ z x, f (z * x) = f z * f x := by
  apply multiplicative_of_finite_common_points K hcompact hzero
  apply finite_common_points_of_slice_fixedPoints K hK hcompact hconvex hunit
    (fun f hf z hz => (zero_lt_one.trans_le (hlower f hf z hz)).ne') hinvariant
  intro L hLK hL hLc hLv hLi z hz
  exact projective_fixedPoint_of_compact_convex L z B hL hLc hLv
    (fun f hf => hunit f (hLK hf))
    (fun f hf => hbound f (hLK hf))
    (fun f hf => hlower f (hLK hf) z hz) (hLi z hz)

end Monoid

section Semiring

variable {S : Type*} [CommSemiring S] [PartialOrder S]

/-- Appendix A.2 turns an actual nonempty additive detecting state space into a
monotone real semiring character without assuming a character or fixed point. -/
theorem exists_character_of_nonempty_stateSet
    (T : S) (k : ℕ) (R : S → ℕ)
    (hzero : ∀ x : S, 0 ≤ x)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hR : ∀ x : S, x ≤ (R x : S))
    (hmul : ∀ z : S, Monotone (fun x : S => z * x))
    (hnonempty : (stateSet T k).Nonempty) :
    ∃ χ : S →+* ℝ, Monotone χ ∧ (k : ℝ) ≤ χ T := by
  have hbound : ∀ f ∈ stateSet T k, ∀ x, 0 ≤ f x ∧ f x ≤ (R x : ℝ) :=
    fun f hf => stateSet_subset_coordinateBox T k R hzero hR hf
  obtain ⟨f, hf, hfmul⟩ := multiplicative_point_of_compact_convex (stateSet T k)
    (fun x => (R x : ℝ)) hnonempty (stateSet_isCompact T k R hzero hR)
    (stateSet_convex T k) (fun _ hf => hf.1) (fun _ hf => hf.2.1) hbound
    (fun f hf z hz => state_one_le hf hunit hz)
    (fun z hz => projective_mapsTo_stateSet T k hunit hmul hz)
  have hfixed : ∀ z : S, z ≠ 0 → projective z f = f := by
    intro z hz
    exact (projective_fixed_iff z f (state_pos hf hunit hz).ne').mpr (hfmul z)
  obtain ⟨χ, hmono, hdetect, _⟩ := character_of_common_fixedPoint T k hunit f hf hfixed
  exact ⟨χ, hmono, hdetect⟩

/-- The same character with its nonnegative codomain made explicit. -/
theorem exists_nnreal_character_of_nonempty_stateSet
    (T : S) (k : ℕ) (R : S → ℕ)
    (hzero : ∀ x : S, 0 ≤ x)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hR : ∀ x : S, x ≤ (R x : S))
    (hmul : ∀ z : S, Monotone (fun x : S => z * x))
    (hnonempty : (stateSet T k).Nonempty) :
    ∃ χ : S →+* ℝ≥0, Monotone χ ∧ (k : ℝ≥0) ≤ χ T := by
  obtain ⟨χ, hmono, hk⟩ := exists_character_of_nonempty_stateSet T k R
    hzero hunit hR hmul hnonempty
  have hnonneg : ∀ x, 0 ≤ χ x := by
    intro x
    simpa only [map_zero] using hmono (hzero x)
  let ψ : S →+* ℝ≥0 :=
    { toFun := fun x => ⟨χ x, hnonneg x⟩
      map_zero' := by apply Subtype.ext; exact map_zero χ
      map_one' := by apply Subtype.ext; exact map_one χ
      map_add' := by intro x y; apply Subtype.ext; exact map_add χ x y
      map_mul' := by intro x y; apply Subtype.ext; exact map_mul χ x y }
  refine ⟨ψ, fun _ _ h => hmono h, ?_⟩
  change ((k : ℝ≥0) : ℝ) ≤ χ T
  simpa only [NNReal.coe_natCast] using hk

end Semiring

end OAI.LinearAlgebra.TensorSpectrum

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Spectrum.Comparison -/
section
/-! # Pointwise compactness of the spectrum -/

open scoped NNReal
open Set

namespace OAI.LinearAlgebra.MatrixExponent.Spectrum

/-- Semiring homomorphisms preserving the order, in the topology of pointwise convergence. -/
def points (T : Type*) [CommSemiring T] [PartialOrder T] : Set (T → ℝ≥0) :=
  {v | ∃ g : T →+* ℝ≥0, Monotone g ∧ ⇑g = v}

variable {S T : Type*} [CommSemiring T] [PartialOrder T]

private theorem closed_points : IsClosed (points T) := by
  have heq : points T =
      {v | v 0 = 0 ∧ v 1 = 1 ∧ (∀ x y, v (x + y) = v x + v y) ∧
        (∀ x y, v (x * y) = v x * v y) ∧ Monotone v} := by
    ext v
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨map_zero g, map_one g, map_add g, map_mul g, hg⟩
    · rintro ⟨hz, ho, ha, hm, hv⟩
      exact ⟨{toFun := v, map_zero' := hz, map_one' := ho, map_add' := ha, map_mul' := hm},
        hv, rfl⟩
  rw [heq]
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_eq (continuous_apply 0) continuous_const).inter <|
    (isClosed_eq (continuous_apply 1) continuous_const).inter <|
    IsClosed.inter ?_ (IsClosed.inter ?_ isClosed_monotone)
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).mul (continuous_apply y))

theorem compact_points (hbound : ∀ a : T, ∃ n : ℕ, a ≤ (n : T)) :
    IsCompact (points T) := by
  choose R hR using hbound
  have box : IsCompact {v : T → ℝ≥0 | ∀ a, v a ∈ Icc 0 (R a : ℝ≥0)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine box.of_isClosed_subset closed_points ?_
  rintro _ ⟨g, hg, rfl⟩ a
  exact ⟨zero_le, by simpa only [map_natCast] using hg (hR a)⟩

/-- If no spectral point realizes the observations, finitely many already
separate them from every point by a positive squared distance. -/
theorem separated (hbound : ∀ a : T, ∃ n : ℕ, a ≤ (n : T)) (i : S → T) (f : S → ℝ≥0)
    (h : ¬ ∃ g : T →+* ℝ≥0, Monotone g ∧ ∀ a, g (i a) = f a) :
    ∃ (U : Finset S) (ε : ℝ), 0 < ε ∧ ∀ g : T →+* ℝ≥0, Monotone g →
      ε ≤ ∑ a ∈ U, ((g (i a) : ℝ) - f a) ^ 2 := by
  classical
  by_cases hn : (points T).Nonempty
  swap
  · exact ⟨∅, 1, zero_lt_one, fun g hg => (hn ⟨g, g, hg, rfl⟩).elim⟩
  have hc := compact_points hbound
  let V (a : S) := {v : T → ℝ≥0 | v (i a) ≠ f a}
  have hopen (a : S) : IsOpen (V a) := isOpen_ne_fun (continuous_apply _) continuous_const
  have hcover : points T ⊆ ⋃ a, V a := by
    rintro _ ⟨g, hg, rfl⟩
    apply mem_iUnion.mpr
    exact not_forall.mp (fun heq => h ⟨g, hg, heq⟩)
  obtain ⟨U, hU⟩ := hc.elim_finite_subcover V hopen hcover
  let d (v : T → ℝ≥0) := ∑ a ∈ U, ((v (i a) : ℝ) - f a) ^ 2
  have hd : Continuous d := by unfold d; fun_prop
  obtain ⟨v, hv, hmin⟩ := hc.exists_isMinOn hn hd.continuousOn
  refine ⟨U, d v, ?_, fun g hg => hmin ⟨g, hg, rfl⟩⟩
  obtain ⟨a, ha, hne⟩ := mem_iUnion₂.mp (hU hv)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, ha,
    sq_pos_of_ne_zero (sub_ne_zero.mpr (fun heq => hne (Subtype.ext heq)))⟩

end OAI.LinearAlgebra.MatrixExponent.Spectrum
end

section
/-! # Absorbing an additive catalyst without order cancellation -/

namespace OAI.LinearAlgebra.MatrixExponent.Spectrum

variable {S : Type*} [CommSemiring S] [PartialOrder S]

/-- Repeating the strict gain pays for an extra factor `D + 1`.
The resulting multiplicative catalyst dominates the unit and works
unchanged for every power. -/
theorem absorb
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : S, 0 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S))
    {x y D s : S} (hy : 1 ≤ y) (h : D + 1 + x * s ≤ D + y * s) :
    ∃ C : ℕ, ∀ r : ℕ, x ^ r ≤ (C : S) * y ^ r := by
  have iterate (n : ℕ) : D + (n : S) + x * ((n : S) * s) ≤ D + y * ((n : S) * s) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      calc
        _ = (D + (n : S) + x * ((n : S) * s)) + (1 + x * s) := by ring
        _ ≤ (D + y * ((n : S) * s)) + (1 + x * s) := hadd _ _ _ ih
        _ = (D + 1 + x * s) + y * ((n : S) * s) := by ring
        _ ≤ (D + y * s) + y * ((n : S) * s) := hadd _ _ _ h
        _ = _ := by ring
  have le_sum (a b : S) : a ≤ b + a := by
    simpa only [zero_add] using hadd _ _ a (hzero b)
  obtain ⟨n, hn⟩ := hbound (x * (D + 1))
  let t := (n : S) * s + (D + 1)
  have ht : 1 ≤ t := (le_sum 1 D).trans (le_sum _ _)
  have hD : D ≤ y * (D + 1) := calc
    D ≤ 1 + D := le_sum D 1
    _ = (D + 1) * 1 := by ring
    _ ≤ (D + 1) * y := hmul _ _ _ hy
    _ = y * (D + 1) := mul_comm _ _
  have hcat : x * t ≤ y * t := calc
    x * t = x * (D + 1) + x * ((n : S) * s) := by unfold t; ring
    _ ≤ D + (n : S) + x * ((n : S) * s) := hadd _ _ _ (hn.trans (le_sum _ _))
    _ ≤ D + y * ((n : S) * s) := iterate n
    _ ≤ y * (D + 1) + y * ((n : S) * s) := hadd _ _ _ hD
    _ = y * t := by unfold t; ring
  obtain ⟨C, hC⟩ := hbound t
  refine ⟨C, fun r => ?_⟩
  calc
    x ^ r = x ^ r * 1 := (mul_one _).symm
    _ ≤ x ^ r * t := hmul _ _ _ ht
    _ ≤ y ^ r * t := TensorSpectrum.catalytic_power_iteration hmul hcat r
    _ ≤ y ^ r * (C : S) := hmul _ _ _ hC
    _ = (C : S) * y ^ r := mul_comm _ _

end OAI.LinearAlgebra.MatrixExponent.Spectrum
end

section
/-!
# Strict spectral comparison

Adjoin the reversed comparison `y ≤ x` to the order, then identify
mutually comparable elements. Any character of the resulting semiring
would contradict the assumed strict inequality. The additive-state
obstruction gives a strict gain in the quotient. Lifting that comparison
provides the catalyst needed for all powers, with one constant overhead.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Spectrum

open scoped NNReal

variable {S : Type*} [CommSemiring S] [PartialOrder S]
variable (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
variable (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
variable {x y : S}

private def extended (x y a b : S) : Prop :=
  ∃ t : S, a + x * t ≤ b + y * t

private theorem extend {a b : S} (h : a ≤ b) : extended x y a b :=
  ⟨0, by simpa using h⟩

include hadd in
private theorem chain {a b c : S} (h : extended x y a b) (k : extended x y b c) :
    extended x y a c := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := k
  refine ⟨s + t, ?_⟩
  calc
    a + x * (s + t) = (a + x * s) + x * t := by ring
    _ ≤ (b + y * s) + x * t := hadd _ _ _ hs
    _ = (b + x * t) + y * s := by ring
    _ ≤ (c + y * t) + y * s := hadd _ _ _ ht
    _ = c + y * (s + t) := by ring

include hadd in
private theorem extAdd {a b : S} (c : S) (h : extended x y a b) :
    extended x y (a + c) (b + c) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, by simpa only [add_right_comm _ c] using hadd _ _ c hs⟩

include hmul in
private theorem extMul {a b : S} (c : S) (h : extended x y a b) :
    extended x y (c * a) (c * b) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨c * s, by simpa only [mul_add, mul_left_comm c] using hmul _ _ c hs⟩

private def con (x y : S) : RingCon S where
  r a b := extended x y a b ∧ extended x y b a
  iseqv := ⟨fun _ => ⟨extend le_rfl, extend le_rfl⟩, fun h => h.symm,
    fun h k => ⟨chain hadd h.1 k.1, chain hadd k.2 h.2⟩⟩
  add' := by
    have f {a b c d : S} (h : extended x y a b) (k : extended x y c d) :
        extended x y (a + c) (b + d) :=
      chain hadd (extAdd hadd c h) (by simpa only [add_comm _ b] using extAdd hadd b k)
    exact fun _ _ _ _ h k => ⟨f h.1 k.1, f h.2 k.2⟩
  mul' := by
    have f {a b c d : S} (h : extended x y a b) (k : extended x y c d) :
        extended x y (a * c) (b * d) :=
      chain hadd (extMul hmul a k) (by simpa only [mul_comm d] using extMul hmul d h)
    exact fun _ _ _ _ h k => ⟨f h.1 k.1, f h.2 k.2⟩

@[instance_reducible]
private def quotientOrder (x y : S) : PartialOrder (con hadd hmul x y).Quotient where
  le := Quotient.lift₂ (extended x y) fun _ _ _ _ h k => propext
    ⟨fun t => chain hadd h.2 (chain hadd t k.1),
     fun t => chain hadd h.1 (chain hadd t k.2)⟩
  le_refl a := Quotient.inductionOn a fun _ => extend le_rfl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ => chain hadd
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h k => Quotient.sound ⟨h, k⟩

include hadd hmul in
/-- A strict inequality at all spectral points allows a single overhead
independent of the power. -/
theorem strictComparison
    (hzero : ∀ a : S, 0 ≤ a) (hunit : ∀ a : S, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) (hy : y ≠ 0)
    (h : ∀ f : S →+* ℝ≥0, Monotone f → f x < f y) :
    ∃ C : ℕ, ∀ r : ℕ, x ^ r ≤ (C : S) * y ^ r := by
  let q := con hadd hmul x y
  let : PartialOrder q.Quotient := quotientOrder hadd hmul x y
  have mono : Monotone q.mk' := fun _ _ h => extend h
  have rev : q.mk' y ≤ q.mk' x := ⟨1, by simp [add_comm]⟩
  have add' : ∀ a b c : q.Quotient, a ≤ b → a + c ≤ b + c :=
    fun a b c => Quotient.inductionOn₃ a b c fun _ _ c => extAdd hadd c
  have mul' : ∀ c : q.Quotient, Monotone (fun a => c * a) :=
    fun c a b => Quotient.inductionOn₃ a b c fun _ _ c => extMul hmul c
  have zero' : ∀ a : q.Quotient, 0 ≤ a :=
    fun a => Quotient.inductionOn a fun a => mono (hzero a)
  have unit' : ∀ a : q.Quotient, a ≠ 0 → 1 ≤ a := by
    rintro a ha
    obtain ⟨a, rfl⟩ := q.mk'_surjective a
    exact mono (hunit a (fun e => ha (by simp [e])))
  have bound' : ∀ a : q.Quotient, ∃ n : ℕ, a ≤ (n : q.Quotient) := by
    intro a
    obtain ⟨a, rfl⟩ := q.mk'_surjective a
    obtain ⟨n, hn⟩ := hbound a
    exact ⟨n, by simpa using mono hn⟩
  choose R hR using bound'
  have hempty : TensorSpectrum.stateSet (0 : q.Quotient) 0 = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hne
    obtain ⟨f, hf, _⟩ := TensorSpectrum.exists_nnreal_character_of_nonempty_stateSet
      0 0 R zero' unit' hR mul' hne
    exact (h (f.comp q.mk') (hf.comp mono)).not_ge (hf rev)
  obtain ⟨m, hm, D, _, hg⟩ := TensorSpectrum.catalyst_of_no_state
    0 0 R add' zero' hR hempty
  simp only [Nat.cast_zero, zero_mul, add_zero] at hg
  obtain ⟨d, rfl⟩ := q.mk'_surjective D
  have h1 : (1 : S) ≤ (m : S) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa [Nat.cast_succ] using hadd _ _ 1 (hzero (n : S))
  have step : q.mk' (d + 1) ≤ q.mk' d := by
    refine le_trans ?_ hg
    simpa [add_comm] using mono (hadd _ _ d h1)
  obtain ⟨s, hs⟩ := step
  exact absorb hadd hmul hzero hbound (hunit y hy) hs

end OAI.LinearAlgebra.MatrixExponent.Spectrum
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Spectrum.Constrained -/
/-!
# Multiplicative states with linear inequalities

The inequalities hold after multiplication by every element. This
ensures invariance under normalized multiplication. In a valued
restriction semiring, nonzero elements can have price below one;
an additive multiple suffices for the fixed-point argument.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Spectrum

open OAI.LinearAlgebra.TensorSpectrum Set

variable {S I : Type*} [CommSemiring S] [PartialOrder S]

theorem constrained_character
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b) (hzero : ∀ a : S, 0 ≤ a)
    (A B : I → S) (c : I → ℝ) (fixed : Set I)
    (lower : ∀ x ≠ 0, ∃ i ∈ fixed, A i = 1 ∧ B i = x)
    (upper : ∀ x, ∃ i ∈ fixed, A i = x ∧ B i = 1)
    (hs : ∀ J : Finset I, ∃ f : S →+ ℝ, f 1 = 1 ∧ Monotone f ∧
      ∀ i, i ∈ fixed ∨ i ∈ J → ∀ U, f (A i * U) ≤ c i * f (B i * U)) :
    ∃ g : S →+* ℝ, Monotone g ∧ ∀ i, g (A i) ≤ c i * g (B i) := by
  choose R hR eR h1 using upper
  let C (i : I) : Set (S → ℝ) := {f | ∀ U, f (A i * U) ≤ c i * f (B i * U)}
  let K := stateSet (0 : S) 0 ∩ ⋂ i, C i
  let V := stateSet (0 : S) 0 ∩ ⋂ i ∈ fixed, C i
  have incl : K ⊆ V := fun _ hf => ⟨hf.1, mem_iInter₂.mpr fun i _ => mem_iInter.mp hf.2 i⟩
  have closed (i : I) : IsClosed (C i) := by
    unfold C
    rw [ofPred_forall]
    exact isClosed_iInter fun U =>
      isClosed_le (continuous_apply _) (continuous_const.mul (continuous_apply _))
  have bound (f : S → ℝ) (hf : f ∈ V) (x : S) : 0 ≤ f x ∧ f x ≤ c (R x) := by
    refine ⟨by rw [← hf.1.1]; exact hf.1.2.2.2.1 (hzero x), ?_⟩
    simpa only [eR, h1, mul_one, hf.1.2.1] using mem_iInter₂.mp hf.2 (R x) (hR x) 1
  have hc : IsCompact V := by
    have hb : IsCompact {f : S → ℝ | ∀ x, f x ∈ Icc 0 (c (R x))} :=
      isCompact_pi_infinite fun _ => isCompact_Icc
    exact hb.of_isClosed_subset
      ((stateSet_isClosed 0 0).inter (isClosed_iInter fun i => isClosed_iInter fun _ => closed i))
      bound
  have compact : IsCompact K :=
    hc.of_isClosed_subset ((stateSet_isClosed 0 0).inter (isClosed_iInter closed)) incl
  have ne : K.Nonempty := by
    have hh : (V ∩ ⋂ i, C i).Nonempty := by
      apply hc.inter_iInter_nonempty C closed
      intro J
      obtain ⟨f, h1, hf, hj⟩ := hs J
      exact ⟨f, ⟨⟨f.map_zero, h1, f.map_add, hf, by simp⟩,
        mem_iInter₂.mpr fun i hi => hj i (.inl hi)⟩, mem_iInter₂.mpr fun i hi => hj i (.inr hi)⟩
    exact hh.mono fun _ h => ⟨h.1.1, h.2⟩
  have convex : Convex ℝ K := by
    apply (stateSet_convex (0 : S) 0).inter
    apply convex_iInter
    intro i f hf g hg a b ha hb _ U
    change a * f (A i * U) + b * g (A i * U) ≤ c i * (a * f (B i * U) + b * g (B i * U))
    calc
      _ ≤ a * (c i * f (B i * U)) + b * (c i * g (B i * U)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf U) ha) (mul_le_mul_of_nonneg_left (hg U) hb)
      _ = _ := by ring
  have nat (f : S → ℝ) (hf : f ∈ K) (n : ℕ) (z : S) : f (n * z) = n * f z := by
    let F : S →+ ℝ := { toFun := f, map_zero' := hf.1.1, map_add' := hf.1.2.2.1 }
    change F _ = _ * F _
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have lo (z : S) (hz : z ≠ 0) : ∃ n : ℕ, 0 < n ∧ ∀ f ∈ K, 1 ≤ f (n * z) := by
    obtain ⟨i, _, ha, hb⟩ := lower z hz
    obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c i))
    refine ⟨n, Nat.cast_pos.mp ((le_max_left _ _).trans_lt hn), fun f hf => ?_⟩
    rw [nat f hf]
    have hl := mem_iInter.mp hf.2 i 1
    simp only [mul_one, ha, hb, hf.1.2.1] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hn.le) (bound f (incl hf) z).1)
  have pos (f : S → ℝ) (hf : f ∈ K) (z : S) (hz : z ≠ 0) : 0 < f z := by
    obtain ⟨n, _, hn⟩ := lo z hz
    have h := zero_lt_one.trans_le (hn f hf)
    rw [nat f hf] at h
    exact pos_of_mul_pos_right h (Nat.cast_nonneg _)
  have invariant (z : S) (hz : z ≠ 0) : MapsTo (projective z) K K := by
    intro f hf
    have hp := pos f hf z hz
    refine ⟨⟨projective_zero z f hf.1.1, projective_one z f hp.ne', ?_, ?_, ?_⟩, ?_⟩
    · intro x y
      unfold projective
      rw [mul_add, hf.1.2.2.1, add_div]
    · exact fun x y h => div_le_div_of_nonneg_right (hf.1.2.2.2.1 (hmul _ _ _ h)) hp.le
    · simp [projective, hf.1.1]
    · refine mem_iInter.mpr fun i U => ?_
      change f (z * (A i * U)) / f z ≤ c i * (f (z * (B i * U)) / f z)
      rw [mul_left_comm z, mul_left_comm z, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mem_iInter.mp hf.2 i (z * U)) hp.le
  have point : ∃ f ∈ K, ∀ z x, f (z * x) = f z * f x := by
    apply multiplicative_of_finite_common_points K compact fun _ hf => hf.1.1
    apply finite_common_points_of_slice_fixedPoints K ne compact convex (fun _ hf => hf.1.2.1)
      (fun f hf z hz => (pos f hf z hz).ne') invariant
    intro L hL hn hc hv hi z hz
    obtain ⟨n, hn', hl⟩ := lo z hz
    have eq (f : S → ℝ) (hf : f ∈ L) : projective ((n : S) * z) f = projective z f := by
      funext x
      unfold projective
      rw [mul_assoc, nat f (hL hf), nat f (hL hf)]
      exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn'.ne')
    obtain ⟨f, hf, he⟩ := projective_fixedPoint_of_compact_convex L ((n : S) * z) (c ∘ R)
      hn hc hv (fun f hf => (hL hf).1.2.1) (fun f hf => bound f (incl (hL hf)))
      (fun f hf => hl f (hL hf)) (fun f hf => by rw [eq f hf]; exact hi z hz hf)
    exact ⟨f, hf, (eq f hf).symm.trans he⟩
  obtain ⟨f, hf, hfmul⟩ := point
  let g : S →+* ℝ :=
    { toFun := f, map_zero' := hf.1.1, map_one' := hf.1.2.1,
      map_add' := hf.1.2.2.1, map_mul' := hfmul }
  refine ⟨g, hf.1.2.2.2.1, fun i => ?_⟩
  change f (A i) ≤ c i * f (B i)
  simpa only [mul_one] using mem_iInter.mp hf.2 i 1

end OAI.LinearAlgebra.MatrixExponent.Spectrum

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Prices.Tensor -/
section
/-!
# Imposing one price bound

For a target r strictly above the tested price of X, replace the
additive functional M(U) by the sum of M(X^n U) / r^n over n.
Shifting the index gives the desired inequality. All earlier linear
inequalities stable under multiplication are preserved.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Prices

variable {T I : Type*} [CommSemiring T] [PartialOrder T]

def StableLE (M : T → ℝ) (a b : T) (c : ℝ) : Prop :=
  ∀ u, M (a * u) ≤ c * M (b * u)

def ProductBound (X : I → T) (p : I → ℝ) (M : T → ℝ) : Prop :=
  ∃ K : ℝ, ∀ w : List I, M (w.map X).prod ≤ K * (w.map p).prod

theorem discount (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a)
    {X : I → T} {p : I → ℝ} {M : T →+ ℝ} (hm : Monotone M) (hpos : 0 < M 1)
    (hbound : ∀ x, ∃ c ≥ 0, StableLE M x 1 c)
    (hb : ProductBound X p M) (i : I) {r : ℝ} (hi : 0 ≤ p i) (hr : p i < r) :
    ∃ N : T →+ ℝ, Monotone N ∧ 0 < N 1 ∧ ProductBound X p N ∧
      StableLE N (X i) 1 r ∧ ∀ a b c, StableLE M a b c → StableLE N a b c := by
  obtain ⟨K, hK⟩ := hb
  have hr0 := hi.trans_lt hr
  let q := p i / r
  have hq : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one (div_nonneg hi hr0.le) ((div_lt_one hr0).mpr hr)
  let t (u : T) (n : ℕ) := M (X i ^ n * u) / r ^ n
  have ht (u : T) (n : ℕ) : 0 ≤ t u n :=
    div_nonneg (by rw [← map_zero M]; exact hm (hzero _)) (pow_nonneg hr0.le n)
  have htest (w : List I) (n : ℕ) :
      t (w.map X).prod n ≤ q ^ n * (K * (w.map p).prod) := by
    have h := hK (List.replicate n i ++ w)
    simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate] at h
    calc
      _ ≤ (K * (p i ^ n * (w.map p).prod)) / r ^ n :=
        div_le_div_of_nonneg_right h (pow_nonneg hr0.le n)
      _ = _ := by unfold q; rw [div_pow]; ring
  have hs (u : T) : Summable (t u) := by
    obtain ⟨m, hm, hu⟩ := hbound u
    refine Summable.of_nonneg_of_le (ht u) ?_ (hq.mul_right (K * m))
    intro n
    have h := hu (X i ^ n)
    rw [mul_comm u, one_mul] at h
    have hn := htest [] n
    simp only [List.map_nil, List.prod_nil, mul_one] at hn
    calc
      _ ≤ (m : ℝ) * M (X i ^ n) / r ^ n :=
        div_le_div_of_nonneg_right h (pow_nonneg hr0.le n)
      _ = t 1 n * m := by unfold t; rw [mul_one]; ring
      _ ≤ q ^ n * K * m := mul_le_mul_of_nonneg_right hn hm
      _ = _ := mul_assoc _ _ _
  let N : T →+ ℝ :=
    { toFun := fun u => ∑' n, t u n
      map_zero' := by simp [t]
      map_add' := fun u v => by
        rw [← (hs u).tsum_add (hs v)]
        exact tsum_congr (fun n => by simp only [t, mul_add, map_add, add_div]) }
  refine ⟨N, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    refine Summable.tsum_le_tsum (fun n => ?_) (hs u) (hs v)
    exact div_le_div_of_nonneg_right (hm (hmul _ _ _ h)) (pow_nonneg hr0.le n)
  · have h := (hs 1).le_tsum 0 (fun n _ => ht 1 n)
    exact hpos.trans_le (by simpa [N, t] using h)
  · refine ⟨(∑' n : ℕ, q ^ n) * K, fun w => ?_⟩
    change (∑' n, t (w.map X).prod n) ≤ _
    rw [mul_assoc, ← tsum_mul_right]
    exact Summable.tsum_le_tsum (htest w) (hs _) (hq.mul_right _)
  · intro u
    rw [one_mul, mul_comm r, ← div_le_iff₀ hr0]
    change (∑' n, t (X i * u) n) / r ≤ ∑' n, t u n
    rw [← tsum_div_const, (hs u).tsum_eq_zero_add]
    have shift (n : ℕ) : t (X i * u) n / r = t u (n + 1) := by
      simp only [t, pow_succ, div_div, mul_assoc]
    simp only [shift]
    exact le_add_of_nonneg_left (ht u 0)
  · intro a b c h u
    change (∑' n, t (a * u) n) ≤ c * ∑' n, t (b * u) n
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) (hs _) ((hs _).mul_left c)
    unfold t
    rw [mul_left_comm (X i ^ n) a, mul_left_comm (X i ^ n) b, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h _) (pow_nonneg hr0.le n)

end OAI.LinearAlgebra.MatrixExponent.Prices
end

section
/-!
# The additive closure envelope

Take the supremum of the old spectral value over tensors obtained from
a restriction with trivial output legs at the added sites.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Prices

variable {S T : Type*} [CommSemiring S] [CommSemiring T]
    [PartialOrder S] [PartialOrder T] {pad : S → T}

theorem Padding.envelope (hp : Padding pad)
    (hadd : ∀ a b c : T, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a) (hbound : ∀ a : T, ∃ (s : S) (n : ℕ), a ≤ pad s * n)
    (f : S →+* ℝ) (hf : Monotone f) :
    ∃ M : T →+ ℝ, M 1 = 1 ∧ Monotone M ∧
      (∀ s x, M (pad s * x) = f s * M x) ∧
      (∀ x r, M x ≤ r ↔ ∀ s, pad s ≤ x → f s ≤ r) := by
  let V (x : T) : Set ℝ := {r | ∃ s, pad s ≤ x ∧ f s = r}
  let M (x : T) := sSup (V x)
  have hn (x : T) : (V x).Nonempty :=
    ⟨f 0, 0, hp.zero.symm ▸ hzero x, rfl⟩
  have hb (n : ℕ) (s : S) (hs : pad s ≤ (n : T)) : f s ≤ n := by
    induction n generalizing s with
    | zero =>
      rw [Nat.cast_zero, ← hp.zero] at hs
      simpa using hf ((hp.le_iff _ _).mp hs)
    | succ n ih =>
      rw [Nat.cast_succ, ← hp.one] at hs
      obtain ⟨a, b, ha, h1, hab⟩ := hp.split hs
      have he := hf ((hp.le_iff _ _).mp h1)
      rw [map_one] at he
      rw [Nat.cast_succ]
      exact (hf hab).trans (by rw [map_add]; exact add_le_add (ih a ha) he)
  have hbd (x : T) : BddAbove (V x) := by
    obtain ⟨a, n, h⟩ := hbound x
    have ha : 0 ≤ f a := by
      rw [← map_zero f]
      exact hf ((hp.le_iff _ _).mp (hp.zero.symm ▸ hzero _))
    refine ⟨f a * n, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨b, hh, h'⟩ := hp.factor (hs.trans h)
    exact (hf h').trans (by rw [map_mul]; exact mul_le_mul_of_nonneg_left (hb n b hh) ha)
  have lo (x : T) (s : S) (hs : pad s ≤ x) : f s ≤ M x :=
    le_csSup (hbd x) ⟨s, hs, rfl⟩
  have hi (x : T) (r : ℝ) : M x ≤ r ↔ ∀ s, pad s ≤ x → f s ≤ r := by
    refine ⟨fun h s hs => (lo x s hs).trans h, fun h => csSup_le (hn x) ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs
  have mono : Monotone M := fun x y h => (hi x _).mpr fun s hs => lo y s (hs.trans h)
  have old (s : S) : M (pad s) = f s :=
    le_antisymm ((hi _ _).mpr fun a ha => hf ((hp.le_iff _ _).mp ha)) (lo _ s le_rfl)
  have zero : M 0 = 0 := by rw [← hp.zero, old, map_zero]
  have one : M 1 = 1 := by rw [← hp.one, old, map_one]
  have hsum (x y : T) : M (x + y) = M x + M y := by
    apply le_antisymm
    · refine (hi _ _).mpr fun s hs => ?_
      obtain ⟨a, b, ha, hb, h⟩ := hp.split hs
      exact (hf h).trans (by rw [map_add]; exact add_le_add (lo x a ha) (lo y b hb))
    · apply le_sub_iff_add_le.mp
      refine (hi x _).mpr fun a ha => ?_
      apply le_sub_comm.mp
      refine (hi y _).mpr fun b hb => ?_
      rw [le_sub_iff_add_le', ← map_add]
      apply lo
      refine (hp.add_le _ _).trans ((hadd _ _ _ ha).trans ?_)
      simpa only [add_comm] using hadd _ _ x hb
  refine ⟨{ toFun := M, map_zero' := zero, map_add' := hsum }, one, mono, ?_, hi⟩
  intro s x
  change M (pad s * x) = f s * M x
  have hs : 0 ≤ f s := by rw [← old, ← zero]; exact mono (hzero _)
  apply le_antisymm
  · refine (hi _ _).mpr fun a ha => ?_
    obtain ⟨b, hb, hab⟩ := hp.factor ha
    exact (hf hab).trans (by rw [map_mul]; exact mul_le_mul_of_nonneg_left (lo x b hb) hs)
  · rcases hs.eq_or_lt with hz | hs
    · rw [← hz, zero_mul, ← zero]
      exact mono (hzero _)
    · rw [mul_comm, ← le_div_iff₀ hs]
      refine (hi x _).mpr fun b hb => ?_
      rw [le_div_iff₀ hs, mul_comm, ← map_mul]
      exact lo _ _ (by rw [hp.mul]; exact hmul _ _ _ hb)

end OAI.LinearAlgebra.MatrixExponent.Prices
end

section
/-!
# Simultaneous price extension

We work with spectral values, i.e. exponentiated unit-scale prices.
The test runs through finite lists with repetitions. It therefore
includes closures that couple arbitrarily many copies.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Prices

variable {S T I : Type*} [CommSemiring T] [PartialOrder T]

/-- Turn the linear closure bounds into a single multiplicative evaluation. -/
theorem character_of_products
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a)
    {X : I → T} {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (M : T →+ ℝ) (hm : Monotone M) (hm1 : 0 < M 1) (hb : ProductBound X p M)
    (hlower : ∀ x ≠ 0, ∃ c, StableLE M 1 x c)
    (hupper : ∀ x, ∃ c ≥ 0, StableLE M x 1 c) :
    ∃ g : T →+* ℝ, Monotone g ∧ (∀ i, g (X i) ≤ p i) ∧
      ∀ a b c, StableLE M a b c → g a ≤ c * g b := by
  classical
  let J := {t : T × T × ℝ // StableLE M t.1 t.2.1 t.2.2 ∨
    ∃ i, X i = t.1 ∧ 1 = t.2.1 ∧ p i < t.2.2}
  let A (j : J) := j.val.1
  let B (j : J) := j.val.2.1
  let C (j : J) := j.val.2.2
  have step (s : Finset J) :
      ∃ N : T →+ ℝ, Monotone N ∧ 0 < N 1 ∧ ProductBound X p N ∧
        (∀ a b c, StableLE M a b c → StableLE N a b c) ∧
        (∀ j ∈ s, StableLE N (A j) (B j) (C j)) := by
    induction s using Finset.induction with
    | empty => exact ⟨M, hm, hm1, hb, fun _ _ _ h => h, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨N, hn, hn1, hN, keep, hs⟩ := ih
      rcases j.property with h | ⟨i, ha, hb, hc⟩
      · refine ⟨N, hn, hn1, hN, keep, fun l hl => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact keep _ _ _ h
        · exact hs _ hl
      · obtain ⟨R, hr, hr1, hR, hj, preserve⟩ :=
          discount hmul hzero hn hn1 (fun x => by
            obtain ⟨c, hc, h⟩ := hupper x
            exact ⟨c, hc, keep _ _ _ h⟩) hN i (hp i) hc
        refine ⟨R, hr, hr1, hR, fun a b c h => preserve a b c (keep a b c h), fun l hl => ?_⟩
        rcases Finset.mem_insert.mp hl with hl | hl
        · subst l
          simpa only [A, B, C, ← ha, ← hb] using hj
        · exact preserve _ _ _ (hs l hl)
  let fixed : Set J := {j | StableLE M (A j) (B j) (C j)}
  have hl (x : T) (hx : x ≠ 0) : ∃ j ∈ fixed, A j = 1 ∧ B j = x := by
    obtain ⟨c, hc⟩ := hlower x hx
    exact ⟨⟨(1, x, c), Or.inl hc⟩, hc, rfl, rfl⟩
  have hu (x : T) : ∃ j ∈ fixed, A j = x ∧ B j = 1 := by
    obtain ⟨c, _, hc⟩ := hupper x
    exact ⟨⟨(x, 1, c), Or.inl hc⟩, hc, rfl, rfl⟩
  have norm (s : Finset J) : ∃ N : T →+ ℝ, N 1 = 1 ∧ Monotone N ∧
      ∀ j, j ∈ fixed ∨ j ∈ s → ∀ u, N (A j * u) ≤ C j * N (B j * u) := by
    obtain ⟨N, hn, hn1, _, keep, hs⟩ := step s
    let R : T →+ ℝ :=
      { toFun := fun x => N x / N 1
        map_zero' := by rw [map_zero, zero_div]
        map_add' := fun x y => by rw [map_add, add_div] }
    refine ⟨R, div_self hn1.ne', fun _ _ h => div_le_div_of_nonneg_right (hn h) hn1.le, ?_⟩
    intro j hj u
    change N (A j * u) / N 1 ≤ C j * (N (B j * u) / N 1)
    rw [← mul_div_assoc]
    have h := hj.elim (fun h => keep _ _ _ h) (hs j)
    exact div_le_div_of_nonneg_right (h u) hn1.le
  obtain ⟨g, hg, h⟩ := Spectrum.constrained_character hmul hzero A B C fixed hl hu norm
  refine ⟨g, hg, ?_, fun a b c hab => h ⟨(a, b, c), Or.inl hab⟩⟩
  intro i
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have hl := h ⟨(X i, 1, r), Or.inr ⟨i, rfl, rfl, hr⟩⟩
  simpa only [A, B, C, map_one, mul_one] using hl

variable [CommSemiring S] [PartialOrder S] {pad : S → T}

theorem Padding.weighted_extension (hp : Padding pad)
    (hadd : ∀ a b c : T, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a)
    (f : S →+* ℝ) (hf : Monotone f)
    (hunit : ∀ x ≠ 0, ∃ s, pad s ≤ x ∧ 0 < f s)
    (hbound : ∀ x, ∃ (s : S) (n : ℕ), x ≤ pad s * n)
    (X : I → T) (p : I → ℝ) :
    (∃ g : T →+* ℝ, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, ∀ s, pad s ≤ (w.map X).prod → f s ≤ (w.map p).prod := by
  constructor
  · rintro ⟨g, hg, he, hu⟩ w s h
    have hn (x : T) : 0 ≤ g x := by rw [← map_zero g]; exact hg (hzero _)
    have ht (w : List I) : g (w.map X).prod ≤ (w.map p).prod := by
      induction w with
      | nil => simp
      | cons i w ih =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_le_mul (hu i) ih (hn _) ((hn _).trans (hu i))
    rw [← he]
    exact (hg h).trans (ht w)
  · intro h
    obtain ⟨M, h1, hm, he, hu⟩ := hp.envelope hadd hmul hzero hbound f hf
    have hb : ProductBound X p M :=
      ⟨1, fun w => by rw [one_mul]; exact (hu _ _).mpr (h w)⟩
    have hn (i : I) : 0 ≤ p i := by
      simpa using h [i] 0 (by rw [hp.zero]; exact hzero _)
    have hlower (x : T) (hx : x ≠ 0) : ∃ c, StableLE M 1 x c := by
      obtain ⟨s, h, hs⟩ := hunit x hx
      refine ⟨(f s)⁻¹, fun u => ?_⟩
      rw [le_inv_mul_iff₀ hs, one_mul, ← he, mul_comm (pad s), mul_comm x]
      exact hm (hmul _ _ _ h)
    have hupper (x : T) : ∃ c ≥ 0, StableLE M x 1 c := by
      obtain ⟨s, n, h⟩ := hbound x
      have hs : 0 ≤ f s := by
        rw [← map_zero f]
        exact hf ((hp.le_iff _ _).mp (hp.zero.symm ▸ hzero _))
      refine ⟨f s * (n : ℝ), mul_nonneg hs (Nat.cast_nonneg _), fun u => ?_⟩
      rw [one_mul, mul_assoc, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul,
        ← he, ← mul_assoc, mul_comm x, mul_comm (pad s * n)]
      exact hm (hmul _ _ _ h)
    obtain ⟨g, hg, hb, hs⟩ :=
      character_of_products hmul hzero hn M hm (by rw [h1]; exact zero_lt_one) hb hlower hupper
    refine ⟨g, hg, ?_, hb⟩
    intro s
    apply le_antisymm
    · have hl := hs (pad s) 1 (f s) (fun u => by rw [one_mul, he])
      simpa using hl
    · rcases le_or_gt (f s) 0 with h | h
      · exact h.trans (by rw [← map_zero g]; exact hg (hzero _))
      · have hl := hs 1 (pad s) (f s)⁻¹ (fun u => by rw [one_mul, he, inv_mul_cancel_left₀ h.ne'])
        rwa [map_one, le_inv_mul_iff₀ h, mul_one] at hl

theorem Padding.extension (hp : Padding pad)
    (hadd : ∀ a b c : T, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a) (hunit : ∀ a : T, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : T, ∃ n : ℕ, a ≤ (n : T))
    (f : S →+* ℝ) (hf : Monotone f) (X : I → T) (p : I → ℝ) :
    (∃ g : T →+* ℝ, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, ∀ s, pad s ≤ (w.map X).prod → f s ≤ (w.map p).prod := by
  refine hp.weighted_extension hadd hmul hzero f hf ?_ ?_ X p
  · exact fun x hx => ⟨1, by rw [hp.one]; exact hunit x hx, by simp⟩
  · intro x
    obtain ⟨n, hn⟩ := hbound x
    exact ⟨1, n, by simpa only [hp.one, one_mul] using hn⟩

end OAI.LinearAlgebra.MatrixExponent.Prices
end

/-! # Assisted costs and simultaneous interpolation -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices

variable {S T : Type*} [CommSemiring S] [CommSemiring T] [PartialOrder S] [PartialOrder T]

/-- Uniform hypotheses for ordinary and valued price extensions. -/
structure ExtensionData (pad : S → T) (f : S →+* ℝ) : Prop where
  padLaw : Padding pad
  mono : Monotone f
  add (a b c : T) : a ≤ b → a + c ≤ b + c
  mul (a b c : T) : a ≤ b → c * a ≤ c * b
  zero (a : T) : 0 ≤ a
  lower : ∀ x ≠ 0, ∃ s, pad s ≤ x ∧ 0 < f s
  upper : ∀ x, ∃ (s : S) (n : ℕ), x ≤ pad s * n

/-- The exponentiated assisted cost. All positive powers and all restrictions
to a tensor with trivial legs at the added sites are tested. -/
def assisted (pad : S → T) (f : S →+* ℝ) (A : T) : ℝ :=
  sSup {r | ∃ (m : ℕ) (B : S), 0 < m ∧ pad B ≤ A ^ m ∧ r = f B ^ (m : ℝ)⁻¹}

namespace ExtensionData
variable {pad : S → T} {f : S →+* ℝ} (H : ExtensionData pad f)
include H

theorem extension_iff {I : Type*} (X : I → T) (p : I → ℝ) :
    (∃ g : T →+* ℝ, Monotone g ∧ (∀ B, g (pad B) = f B) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, ∀ B, pad B ≤ (w.map X).prod → f B ≤ (w.map p).prod :=
  H.padLaw.weighted_extension H.add H.mul H.zero f H.mono H.lower H.upper X p

theorem exists_extension :
    ∃ g : T →+* ℝ, Monotone g ∧ ∀ B, g (pad B) = f B := by
  obtain ⟨g, hg, he, _⟩ := (H.extension_iff (fun _ : Empty => 1) (fun _ => 1)).mpr
    (by
      intro w B h
      cases w with
      | nil =>
        change pad B ≤ 1 at h
        rw [← H.padLaw.one] at h
        simpa using H.mono ((H.padLaw.le_iff B 1).mp h)
      | cons i _ => exact i.elim)
  exact ⟨g, hg, he⟩

private theorem nonneg (A : S) : 0 ≤ f A := by
  rw [← map_zero f]
  exact H.mono ((H.padLaw.le_iff _ _).mp (H.padLaw.zero.symm ▸ H.zero _))

private theorem value_nonneg {g : T →+* ℝ} (hg : Monotone g) (B : T) :
    0 ≤ g B := by simpa using hg (H.zero B)

theorem assisted_minimum (A : T) :
    IsLeast {r | ∃ g : T →+* ℝ,
      Monotone g ∧ (∀ B, g (pad B) = f B) ∧ g A = r} (assisted pad f A) := by
  let V : Set ℝ := {r | ∃ (m : ℕ) (B : S), 0 < m ∧ pad B ≤ A ^ m ∧
    r = f B ^ (m : ℝ)⁻¹}
  have hv : 0 ∈ V :=
    ⟨1, 0, by decide, by rw [H.padLaw.zero]; exact H.zero _, by simp⟩
  have upper (g : T →+* ℝ) (hg : Monotone g) (he : ∀ B, g (pad B) = f B) :
      g A ∈ upperBounds V := by
    rintro _ ⟨m, B, hm, hB, rfl⟩
    rw [Real.rpow_inv_le_iff_of_pos (H.nonneg _) (H.value_nonneg hg _) (Nat.cast_pos.mpr hm),
      Real.rpow_natCast, ← map_pow, ← he]
    exact hg hB
  have lower (g : T →+* ℝ) (hg : Monotone g) (he : ∀ B, g (pad B) = f B) :
      assisted pad f A ≤ g A := csSup_le ⟨0, hv⟩ (upper g hg he)
  have hb : BddAbove V := by
    obtain ⟨g, hg, he⟩ := H.exists_extension
    exact ⟨g A, upper g hg he⟩
  have hp : 0 ≤ assisted pad f A := le_csSup hb hv
  have test (m : ℕ) (B : S) (h : pad B ≤ A ^ m) : f B ≤ assisted pad f A ^ m := by
    by_cases hm : m = 0
    · subst m
      rw [pow_zero, ← H.padLaw.one] at h
      simpa using H.mono ((H.padLaw.le_iff B 1).mp h)
    · have hm' := Nat.pos_of_ne_zero hm
      rw [← Real.rpow_natCast, ← Real.rpow_inv_le_iff_of_pos (H.nonneg _) hp
        (Nat.cast_pos.mpr hm')]
      exact le_csSup hb ⟨m, B, hm', h, rfl⟩
  obtain ⟨g, hg, he, hA⟩ := (H.extension_iff (fun _ : Unit => A) (fun _ => assisted pad f A)).mpr
    (by
      intro w B h
      have hm : pad B ≤ (List.replicate w.length A).prod := by simpa using h
      have hA := hm.trans_eq (List.prod_replicate w.length A)
      simpa [List.prod_replicate] using test w.length B hA)
  refine ⟨⟨g, hg, he, le_antisymm (hA ()) (lower g hg he)⟩, ?_⟩
  rintro _ ⟨g', hg', he', rfl⟩
  exact lower g' hg' he'

/-- The product test in terms of assisted costs. -/
theorem assisted_extension_iff {I : Type*}
    (X : I → T) (p : I → ℝ) :
    (∃ g : T →+* ℝ, Monotone g ∧
      (∀ B, g (pad B) = f B) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, assisted pad f (w.map X).prod ≤ (w.map p).prod := by
  constructor
  · rintro ⟨g, hg, he, hu⟩ w
    refine ((H.assisted_minimum _).2 ⟨g, hg, he, rfl⟩).trans ?_
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons]
      refine (g.map_mul _ _).trans_le ?_
      exact mul_le_mul (hu i) ih (H.value_nonneg hg _) ((H.value_nonneg hg _).trans (hu i))
  · intro h
    refine (H.extension_iff X p).mpr fun w B hB => ?_
    obtain ⟨g, hg, he, hA⟩ := (H.assisted_minimum (w.map X).prod).1
    exact ((he B).symm.trans_le (hg hB)).trans (hA.trans_le (h w))

/-- Interpolate all tensor evaluations at once, preserving the old price. -/
theorem interpolate
    (g h : T →+* ℝ) (hg : Monotone g) (hh : Monotone h)
    (eg : ∀ B, g (pad B) = f B) (eh : ∀ B, h (pad B) = f B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ k : T →+* ℝ, Monotone k ∧ (∀ B, k (pad B) = f B) ∧
      ∀ A, k A ≤ g A ^ t * h A ^ (1 - t) := by
  let p (A : T) := g A ^ t * h A ^ (1 - t)
  have ep (w : List (T)) : p w.prod = (w.map p).prod := by
    induction w with
    | nil => simp [p]
    | cons X w ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
      unfold p
      rw [map_mul, map_mul, Real.mul_rpow (H.value_nonneg hg _) (H.value_nonneg hg _),
        Real.mul_rpow (H.value_nonneg hh _) (H.value_nonneg hh _)]
      exact mul_mul_mul_comm _ _ _ _
  apply (H.extension_iff id p).mpr
  intro w B hB
  rw [List.map_id] at hB
  rw [← ep]
  have hz := H.nonneg B
  have ht1 := sub_nonneg.mpr ht'
  have e : f B = f B ^ t * f B ^ (1 - t) := by
    rw [← Real.rpow_add_of_nonneg hz ht ht1, add_sub_cancel, Real.rpow_one]
  rw [e]
  exact mul_le_mul (Real.rpow_le_rpow hz ((eg B).symm.trans_le (hg hB)) ht)
    (Real.rpow_le_rpow hz ((eh B).symm.trans_le (hh hB)) ht1)
    (Real.rpow_nonneg hz _) (Real.rpow_nonneg (H.value_nonneg hg _) _)

end ExtensionData
end OAI.LinearAlgebra.MatrixExponent.Prices
end

/-!
# Extending an ordinary tensor price

We use spectral values so that zero needs no infinite logarithm.
By `pad_le_ofRaw_iff`, testing `pad U B ≤ A` is equivalent (for
monotone prices) to testing every simultaneous closure of A at U.
Each functional has access to the entire local space of its site.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S U : Type} [Field K] [Fintype S] [Nonempty S] [Fintype U]

private theorem data (f : Tensor K S →+* ℝ) (hf : Monotone f) :
    Prices.ExtensionData (pad U) f := by
  refine ⟨padding U, hf, add_le_add_right, mul_le_mul_left, zero_le, ?_, ?_⟩
  · intro x hx
    exact ⟨1, by rw [(padding U).one]; exact one_le x hx, by simp⟩
  · intro x
    obtain ⟨n, hn⟩ := exists_bound x
    exact ⟨1, n, by rw [(padding U).one, one_mul]; exact hn⟩

theorem extension_iff {I : Type*} (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (X : I → Tensor K (S ⊕ U)) (p : I → ℝ) :
    (∃ g : Tensor K (S ⊕ U) →+* ℝ, Monotone g ∧
      (∀ B, g (pad U B) = f B) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, ∀ B, pad U B ≤ (w.map X).prod → f B ≤ (w.map p).prod :=
  (data (U := U) f hf).extension_iff X p

theorem exists_extension (f : Tensor K S →+* ℝ) (hf : Monotone f) :
    ∃ g : Tensor K (S ⊕ U) →+* ℝ, Monotone g ∧ ∀ B, g (pad U B) = f B :=
  (data (U := U) f hf).exists_extension

/-- The exponentiated assisted cost. All positive powers and all restrictions
to a tensor with trivial legs at the added sites are tested. -/
def assisted (f : Tensor K S →+* ℝ) (A : Tensor K (S ⊕ U)) : ℝ :=
  Prices.assisted (pad U) f A

theorem assisted_minimum (f : Tensor K S →+* ℝ) (hf : Monotone f) (A : Tensor K (S ⊕ U)) :
    IsLeast {r | ∃ g : Tensor K (S ⊕ U) →+* ℝ,
      Monotone g ∧ (∀ B, g (pad U B) = f B) ∧ g A = r} (assisted f A) :=
  (data (U := U) f hf).assisted_minimum A

/-- The product test in terms of assisted costs. -/
theorem assisted_extension_iff {I : Type*} (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (X : I → Tensor K (S ⊕ U)) (p : I → ℝ) :
    (∃ g : Tensor K (S ⊕ U) →+* ℝ, Monotone g ∧
      (∀ B, g (pad U B) = f B) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, assisted f (w.map X).prod ≤ (w.map p).prod :=
  (data (U := U) f hf).assisted_extension_iff X p

/-- Interpolate all tensor evaluations at once, preserving the old price. -/
theorem interpolate (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (g h : Tensor K (S ⊕ U) →+* ℝ) (hg : Monotone g) (hh : Monotone h)
    (eg : ∀ B, g (pad U B) = f B) (eh : ∀ B, h (pad U B) = f B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ k : Tensor K (S ⊕ U) →+* ℝ, Monotone k ∧ (∀ B, k (pad U B) = f B) ∧
      ∀ A, k A ≤ g A ^ t * h A ^ (1 - t) :=
  (data (U := U) f hf).interpolate g h hg hh eg eh ht ht'

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end


