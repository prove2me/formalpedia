-- Prove2me | Definitions.hex_ab.hex_85.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_IsOpenQuotientMapArt0
-- name    : Development_WeilBound_CoreStatements_PlaceConnectedComponents_IsOpenQuotientMapArt0
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:51:27.51007+00:00
-- url     : https://prove2.me/theorems/ab853f65-9fc0-5073-adbf-56f5ddf0f155
-- title:
--   Is Open Quotient Map Art0
-- statement:
--   Definitions and structural lemmas for Is Open Quotient Map Art0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlaceConnectedComponents/IsOpenQuotientMapArt0.lean

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_30.hex_9b.Def_GroundTheory_GlobalFields_GlobalArtinMap_Kernel
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_b1.hex_77.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_ArtinA
import Definitions.hex_30.hex_f5.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_ArtinKer
import Theorems.hex_10.hex_69.Thm_GroundTheory_Global_IdeleGroup_t2Space

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.B1 Formalism.L2.Host GlobalTheory.HeckeGal
open GroundTheory.LocalField GroundTheory.Global GroundTheory.Global.SemiLocal
namespace PositivityTheory.FamInh
variable (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
def art0 : Ideles E →* Gab E Ω :=
  (topologicalAbelianizationEquiv E Ω).symm.toMulEquiv.toMonoidHom.comp
    ((artinMap E Ω).comp (GroundTheory.Global.IdeleClassGroup.mk E))
variable {E Ω}
def res (L : IntermediateField E Ω) [IsAbelianGalois E L] : Gab E Ω →* (L ≃ₐ[E] L) :=
  (restrictAb L (le_maximalAbelianExtension L)).comp (topologicalAbelianizationEquiv E Ω).toMulEquiv.toMonoidHom
instance : T2Space (Gab E Ω) := by
  have : T2Space (maximalAbelianExtension E Ω ≃ₐ[E] maximalAbelianExtension E Ω) := krullTopology_t2
  exact (topologicalAbelianizationEquiv E Ω).symm.toHomeomorph.t2Space
variable {v : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω}
end PositivityTheory.FamInh
end


