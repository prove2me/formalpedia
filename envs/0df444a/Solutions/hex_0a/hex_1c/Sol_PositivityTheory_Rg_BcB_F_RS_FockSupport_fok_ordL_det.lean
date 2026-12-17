-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.RS.FockSupport.fok_ordL_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:28:38.96306+00:00
-- url     : https://prove2.me/submissions/53660568-04f7-4461-ad25-ca6c39ddfb96

import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_bc.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_PCtSatB
import Definitions.hex_d7.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_QuadraticCharacterNorms_HcHecke
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_e1.hex_6f.Thm_GlobalTheory_GLintCover_det_v
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.RS.FockSupport
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.RS.FockSupport
theorem _root_.solution {w : Pl E} {p : ℕ} {κ : GLw p w} (hκ : κ ∈ KGL w p) :
    ordL ((GeneralLinearGroup.det κ : (w.adicCompletion E)ˣ) : w.adicCompletion E) = 0 := by
  have hv : Valued.v ((GeneralLinearGroup.det κ : (w.adicCompletion E)ˣ) : w.adicCompletion E) = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, GlobalTheory.GLintCover.det_v hκ]
  have h1 : Valued.v ((GeneralLinearGroup.det κ : (w.adicCompletion E)ˣ) : w.adicCompletion E) ≠ 0 := by
    rw [hv]; exact one_ne_zero
  unfold ordL
  rw [dif_neg h1]
  have e : WithZero.unzero h1 = 1 := by
    rw [← WithZero.coe_inj, WithZero.coe_unzero, hv]; rfl
  rw [e, toAdd_one, neg_zero]
end PositivityTheory.Rg.BcB.F.RS.FockSupport
