-- Prove2me | solution 1 for GlobalTheory.T.abelian_of_fieldExtension_pullback_proper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:07:08.840044+00:00
-- url     : https://prove2.me/submissions/6d858998-eacc-464f-a21d-bef696bb2752

import Mathlib
import Definitions.hex_ae.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianOfFieldExtensionPullbackProper
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
import Definitions.hex_98.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianOfFieldExtensionPullbackProperStatement
import Theorems.hex_81.hex_ea.Thm_GlobalTheory_Mum_GenDesc_abelian_of_field_of_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K K' : Type) [Field K] [Field K'] (i : K →+* K') (G : Over (Sp K)) [GrpObj G] (B : Over (Sp K')) [GrpObj B] (φ : B.left ⟶ G.left) (g : ℕ), IsSemiAbelian G → IsGrpPullback B G (spMap i) φ → IsProper B.hom → SmoothOfRelativeDimension g B.hom → IsAbelianScheme G ∧ SmoothOfRelativeDimension g G.hom := by
  first | exact @GlobalTheory.Mum.GenDesc.abelian_of_field_of_pullback | exact GlobalTheory.Mum.GenDesc.abelian_of_field_of_pullback | (intros; apply GlobalTheory.Mum.GenDesc.abelian_of_field_of_pullback <;> assumption)
end _root_.GlobalTheory.T
