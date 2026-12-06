-- Prove2me | solution 3 for GlobalTheory.SgGlob.LocModel.secondCountable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T06:08:25.774604+00:00
-- url     : https://prove2.me/submissions/2a7a86b6-1270-4dfe-b808-17f6cbafd49b

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_3b.hex_62.Thm_GlobalTheory_LocAtTopology_secondCountable_localField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {K B : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing B] [Algebra K B] [TopologicalSpace B] [IsModuleTopology K B]
theorem _root_.solution : SecondCountableTopology K := by
  first
  | exact (GlobalTheory.LocAtTopology.secondCountable_localField K)
  | (intros; exact (GlobalTheory.LocAtTopology.secondCountable_localField K))
  | (apply GlobalTheory.LocAtTopology.secondCountable_localField <;> first | assumption | infer_instance)
