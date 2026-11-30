-- Prove2me | solution 1 for RootFieldNumerics.Ref.div_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:52:26.907933+00:00
-- url     : https://prove2.me/submissions/921aa8c4-5d8d-4c4d-b823-588457ef341a

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_bf.hex_82.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnitRatioDivisorSupportEq
import Definitions.hex_67.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeNormMembership
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_d5.hex_a8.Def_Development_WeilBound_CoreStatements_FlagImmersions_DivCycleEqZeroOfNotMemZ
import Theorems.hex_82.hex_c0.Thm_RootFieldNumerics_Ref_half_bound
import Theorems.hex_e1.hex_89.Thm_RootFieldNumerics_Ref_div_const_off
import Theorems.hex_49.hex_2a.Thm_RootFieldNumerics_Ref_div_const_on
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
namespace RootFieldNumerics.Ref
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    (y : (Σ k, ι k) → Ω) {d : ℕ} (hA : IsArithVar (mCoordIdeal y) d) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmT : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ T)
    {f g : MRing ι} {df dg : K → ℕ} (hf : IsMultiHomog f df) (hg : IsMultiHomog g dg)
    (hfP : f ∉ mCoordIdeal y) (hgP : g ∉ mCoordIdeal y) {u : Ω} (hu : aeval y f = u * aeval y g)
    (hval : ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → ∀ W : ValuationSubring Ω, (∀ p, y p / y ⟨p.1, c p.1⟩ ∈ W) →
      (m : Ω) * (u * ∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k))) ^ q ∈ W ∧
      (m : Ω) * ((u * ∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k)))⁻¹) ^ q ∈ W) :
    (∀ W, charOf W ∉ T → divCycle (mCoordIdeal y) f W = divCycle (mCoordIdeal y) g W) ∧
      ∀ W, charOf W ∈ T → |(divCycle (mCoordIdeal y) f W : ℝ) - divCycle (mCoordIdeal y) g W| ≤
        ((padicValNat (charOf W) m : ℝ) / q) * divCycle (mCoordIdeal y) (C (charOf W : ℤ)) W := by
  have hP : (mCoordIdeal y).IsPrime := hA.2.1.1
  have hH : IsHorizontal (mCoordIdeal y) := hA.2.2.1
  have hf0 : aeval y f ≠ 0 := fun h =>
    hfP (GroundTheory.Heights₂.Heights.LowerBoundFree.mem_mCoordIdeal_of_aeval_eq_zero y hf h)
  have hu0 : u ≠ 0 := fun h => hf0 (by rw [hu, h, zero_mul])
  have h1 := half_bound y hP hH hm hf hg hfP hgP hu fun c hc W hW => (hval c hc W hW).1
  have h2 := half_bound y hP hH (q := q) hm hg hf hgP hfP (u := u⁻¹)
    (by rw [hu, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]) fun c hc W hW => by
      have := (hval c hc W hW).2
      rw [mul_inv, ← Finset.prod_inv_distrib] at this
      convert this using 5 with k
      rw [← zpow_neg]
      congr 1
      ring
  refine ⟨fun W hW => ?_, fun W hW => ?_⟩
  · have h0 : divCycle (mCoordIdeal y) (C (m : ℤ)) W = 0 := div_const_off hm fun h => hW (hmT _ h.1 h.2)
    have a1 := h1 W
    have a2 := h2 W
    rw [h0, zero_add] at a1 a2
    exact Nat.eq_of_mul_eq_mul_left hq (le_antisymm a2 a1)
  · have h0 := div_const_on hP hH hm (hT _ hW)
    have a1 := h1 W
    have a2 := h2 W
    rw [h0] at a1 a2
    have b1 := (Nat.cast_le (α := ℝ)).2 a1
    have b2 := (Nat.cast_le (α := ℝ)).2 a2
    push_cast at b1 b2
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rw [div_mul_eq_mul_div, le_div_iff₀ hq', ← abs_of_pos hq', ← abs_mul, abs_le]
    constructor <;> nlinarith
end RootFieldNumerics.Ref
