-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.frobenius_sq_mem_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:43:22.923842+00:00
-- url     : https://prove2.me/submissions/0ceb30ff-1fe3-458a-b44a-a6cde57cedf9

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
import Theorems.hex_60.hex_81.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_idempotent_mem_invariants_letter
import Theorems.hex_2e.hex_36.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_frobenius_pow_smul_series
import Theorems.hex_44.hex_91.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_gamma_smul_series
import Theorems.hex_37.hex_a0.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_Nl_le_N
import Theorems.hex_12.hex_0d.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_letE_mul_self
import Theorems.hex_30.hex_ae.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_letE_smul_of_mem_Nl
import Theorems.hex_3c.hex_74.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_Nl_le_N
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self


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
theorem _root_.solution (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) (i : ZMod n) {m : W.DD T}
    (hm : m ∈ W.Nl T i) : ((W.φD T) ^ 2) m ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T i 2 := by
  obtain ⟨⟨r, bb, hbΔ, hspan, -⟩, -⟩ := hmod
  have hmN := MC.Nl_le_N W T i hm
  have hme := MC.letE_smul_of_mem_Nl W hm
  obtain ⟨a, ha, -⟩ := hspan m hmN
  have e1 : m = ∑ k, a k • ((letE i : LetA O n) • bb k) := by
    conv_lhs => rw [← hme, ha]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul, mul_comm]
  rw [e1, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [frobenius_pow_smul_series]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨?_, ?_, ?_⟩, rfl⟩)
  · exact (W.N T).smul_mem _ (hbΔ k).1
  · rw [smul_smul, MC.letE_mul_self]
  · intro g hg
    rw [gamma_smul_series, (hbΔ k).2 g hg, idempotent_mem_invariants_letter i g hg]
end Formalism.MainNotions.N.Pv.LocalLengthBound
