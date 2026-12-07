-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Split.chS_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:45:40.499642+00:00
-- url     : https://prove2.me/submissions/2531571e-2aca-4b91-8430-7cbf2627bab0

import Definitions.hex_78.hex_77.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnr
import Definitions.hex_56.hex_86.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplitA
import Definitions.hex_d7.hex_bb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplitL
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_f5.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormUniformiserEqInvAbsNorm
import Definitions.hex_dc.hex_32.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplit
import Theorems.hex_af.hex_0f.Thm_GlobalTheory_ThK_Dbl_Split_norm_unif_cpow
import Theorems.hex_8e.hex_49.Thm_GlobalTheory_ChrWUnif_chrW_unifAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Split
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory.ThK PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locpair PositivityTheory.ThKH.Locrep
open GlobalTheory.Doubling (absE)
open GlobalTheory.SplitFlip (invT)
open Matrix (fromBlocks fromRows GeneralLinearGroup)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {Y : Spc F E n}
namespace GlobalTheory.ThK.Dbl.Split
theorem _root_.solution {χ : Chr F E} {τ : E →ₐ[F] Fv F v} (h : UnrAt χ (splitPrime τ)) (s : ℂ) :
    chS χ τ s (unifAt v) = val χ (splitPrime τ) * npow v (-s) := by
  rw [← GlobalTheory.ChrWUnif.chrW_unifAt F E χ v τ h, ← norm_unif_cpow]; rfl
end GlobalTheory.ThK.Dbl.Split
