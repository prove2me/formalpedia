-- Prove2me | solution 1 for GlobalTheory.SiegelLawDblTargetF.char_det_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:29:01.037476+00:00
-- url     : https://prove2.me/submissions/ccb3a096-eef9-4482-9728-b6a8ad2b95aa

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_75.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenber
import Definitions.hex_d6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationValueAtOriginLeviFactor
import Definitions.hex_24.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicGLCircleCharacterTrivialOnDetOne
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalLagrangianIntegralSiegelParabolicTransfo
import Definitions.hex_7e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceSiegelLawDiagonalLagrangianCharacter
import Definitions.hex_ab.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharEqOneOfTrivialOverSplitPlacesCmStatement
import Definitions.hex_df.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionAdelesStableRangeOneStatement
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilSectionLawDiagonalLagrangian
import Theorems.hex_e9.hex_26.Thm_GlobalTheory_SiegelLawDblTargetF_two_isUnit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_0e.hex_da.Thm_GlobalTheory_T_extensionAdeles_stableRange_one
import Theorems.hex_c8.hex_bb.Thm_GlobalTheory_T_special_linear_generated_by_transvections
import Theorems.hex_17.hex_b3.Thm_GlobalTheory_glChar_transvection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.SiegelLawDblTargetF
namespace GlobalTheory.SiegelLawDblTargetF
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (α : GL (Fin n) (AF F ⊗[F] E) →* Circle) (a : GL (Fin n) (AF F ⊗[F] E))
    (ha : Matrix.GeneralLinearGroup.det a = 1) : α a = 1 :=
  MonoidHom.mem_ker.mp (GlobalTheory.T.special_linear_generated_by_transvections (AF F ⊗[F] E) (GlobalTheory.T.extensionAdeles_stableRange_one F E) n α.ker
    (fun i j hij t u hu => MonoidHom.mem_ker.mpr (GlobalTheory.glChar_transvection (two_isUnit F E) α i j hij t u hu)) a ha)
end GlobalTheory.SiegelLawDblTargetF
