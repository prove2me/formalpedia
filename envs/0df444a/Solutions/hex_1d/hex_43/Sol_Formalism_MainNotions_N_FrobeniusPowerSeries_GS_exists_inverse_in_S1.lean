-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.GS.exists_inverse_in_S1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:37:17.517301+00:00
-- url     : https://prove2.me/submissions/44317ddd-a60a-4881-8b5c-08dd6577b45c

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Theorems.hex_33.hex_97.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_____cc_7c062fb0dc6c
import Theorems.hex_2a.hex_46.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_mem_invariants_of_mem_S1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.GS
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
variable {W}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.GS
theorem _root_.solution (hR : RD W) {r : LetA O n} (hr : r ∈ S1 W) : ∃ r' ∈ S1 W, r * r' = 1 := by
  have hrΔ := mem_invariants_of_mem_S1 W hr
  obtain ⟨y, hy, rfl⟩ := hr
  have hcc := π₀₁_cc hR
  have hu : IsUnit (1 + W.π₀ * y) := by
    rw [Pi.isUnit_iff]
    intro i
    rw [PowerSeries.isUnit_iff_constantCoeff]
    show IsUnit (constantCoeff (1 + W.π₀₁ * y i))
    rw [map_add, map_mul, hcc, zero_mul, add_zero, map_one]
    exact isUnit_one
  set z : LetA O n := ((hu.unit⁻¹ : (LetA O n)ˣ) : LetA O n) with hzdef
  have hz : (1 + W.π₀ * y) * z = 1 := hu.mul_val_inv
  have hzΔ : z ∈ W.AΔ := by
    intro δ hδ
    have h1 : (1 + W.π₀ * y) * W.γA δ z = 1 := by
      have := congrArg (W.γA δ) hz
      rw [map_mul, map_one, hrΔ δ hδ] at this
      exact this
    calc W.γA δ z = (1 + W.π₀ * y) * z * W.γA δ z := by rw [hz, one_mul]
      _ = z * ((1 + W.π₀ * y) * W.γA δ z) := by ring
      _ = z := by rw [h1, mul_one]
  refine ⟨z, ⟨-(y * z), W.AΔ.neg_mem (W.AΔ.mul_mem hy hzΔ), ?_⟩, hz⟩
  linear_combination hz
end Formalism.MainNotions.N.FrobeniusPowerSeries.GS
