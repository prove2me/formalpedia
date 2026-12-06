-- Prove2me | solution 2 for GlobalTheory.TransT.locP_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:26:43.944229+00:00
-- url     : https://prove2.me/submissions/f232a438-3101-4511-8c4b-fb5f636f814f

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_fe.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralRowFrameMapIsometry
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameAdmissibleOfCongrUnitriangularStatement
import Definitions.hex_ee.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagCoefIntegralOfLocalIntegralStatement
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvUnitriangularMoveFrameMemFlagSubspaceStatement
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTermTranslateByAdaptedLatticeAutomorphisms
import Theorems.hex_5d.hex_c8.Thm_Formalism_L2_SG_Pf_smul_O
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TransT
open IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace GlobalTheory.TransT
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (M : Submodule (𝓞 E) S.V) {k : E} (hk : IA P k) {x : S.V}
    (hx : x ∈ (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal M)) :
    k • x ∈ (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal M) := by
  obtain ⟨s, hs, o, ho⟩ := hk
  obtain ⟨t, ht, htx⟩ := hx
  refine ⟨s * t, P.asIdeal.primeCompl.mul_mem hs ht, ?_⟩
  have e : (s * t) • (k • x) = o • (t • x) := by
    rw [Formalism.L2.SG.Pf.smul_O, Formalism.L2.SG.Pf.smul_O o, Formalism.L2.SG.Pf.smul_O t, smul_smul, smul_smul]
    congr 1
    push_cast
    rw [← ho]; ring
  rw [e]
  exact M.smul_mem o htx
end GlobalTheory.TransT
