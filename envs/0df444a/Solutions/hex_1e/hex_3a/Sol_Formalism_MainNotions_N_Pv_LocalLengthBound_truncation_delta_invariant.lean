-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.truncation_delta_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:44:37.578989+00:00
-- url     : https://prove2.me/submissions/368f4465-23a7-4c8a-9644-a5017162a74a

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
import Theorems.hex_23.hex_04.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_prime_natCast_ne_zero
import Theorems.hex_44.hex_91.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_gamma_smul_series
import Theorems.hex_b7.hex_67.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_frobenius_pow_gamma_comm
import Theorems.hex_07.hex_56.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_prime_pow_component_ne_zero
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_6e.hex_d8.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_cancel_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.WachCoordinates Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) [IsDomain O]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (i : ZMod n) (j M X σ : ℕ) {w z : W.DD T}
    (hwD : Formalism.MainNotions.CrystallineLiftingInputs.DL W T i w) (hz : Formalism.MainNotions.CrystallineLiftingInputs.IsTrunc W T i j M X σ w z) :
    ∀ g ∈ W.DelF, W.γD T g z = z := by
  intro g hg
  obtain ⟨cc, r, s, hser, hrs, rfl⟩ := hz
  have hs : ∀ y, W.γA g (s y) = s y := by
    intro y
    obtain ⟨⟨a, ha⟩, -⟩ := (hrs y).1
    have hr : r y ∈ W.AΔ := by
      rw [ha]
      exact Subalgebra.sum_mem _ fun k _ =>
        W.AΔ.mul_mem (W.AΔ.algebraMap_mem _) (W.AΔ.pow_mem hR.1 _)
    have e1 := (hrs y).2
    apply Formalism.MainNotions.UnusedSlot80.ToolsR.cancel_comp (prime_pow_component_ne_zero (prime_natCast_ne_zero W) (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y))
    have e2 := congrArg (W.γA g) e1
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, hr g hg] at e2
    rw [e2, e1]
  rw [map_sub, map_smul, map_sum, ← frobenius_pow_gamma_comm, hwD.2 g hg]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [gamma_smul_series, hs y, ← frobenius_pow_gamma_comm, ((hser.2.1 y).1).2 g hg]
end Formalism.MainNotions.N.Pv.LocalLengthBound
