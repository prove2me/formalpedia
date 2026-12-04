-- Prove2me | solution 1 for GlobalTheory.SgGlob.LocModel.int_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:31:41.974145+00:00
-- url     : https://prove2.me/submissions/e7f46b1d-5615-4039-85b3-438d3b5a77e1

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit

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
variable {K B : Type} [Field K] [ValuativeRel K] [CommRing B] [Algebra K B]
namespace GlobalTheory.SgGlob.LocModel
theorem _root_.solution (cj : B ≃ₐ[K] B) {x : B} (hx : IsIntegral 𝒪[K] x) : IsIntegral 𝒪[K] (cj x) :=
  hx.map (cj.restrictScalars 𝒪[K]).toAlgHom
end GlobalTheory.SgGlob.LocModel
