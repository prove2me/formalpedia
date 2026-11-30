-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.length_map_quot_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:26:35.951691+00:00
-- url     : https://prove2.me/submissions/4a345b8b-1337-4537-a324-7efc91c9ce29

import Definitions.hex_59.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero
import Definitions.hex_ae.hex_97.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthEqKerAddRange
import Definitions.hex_cd.hex_60.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_LengthMapQuotLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG Formalism.NG.IdempotentNormalFormsRhoFacts
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution {O X Y : Type*} [CommRing O] [AddCommGroup X] [Module O X] [AddCommGroup Y]
    [Module O Y] (f : X →ₗ[O] Y) (S S' : Submodule O X) :
    Module.length O (↥(S.map f) ⧸ (S'.map f).comap (S.map f).subtype) ≤
      Module.length O (S ⧸ S'.comap S.subtype) := by
  refine Module.length_le_of_surjective
    ((S'.comap S.subtype).mapQ ((S'.map f).comap (S.map f).subtype) (f.submoduleMap S) ?_) ?_
  · intro x hx
    exact Submodule.mem_map_of_mem hx
  · intro y
    obtain ⟨y0, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨x, rfl⟩ := LinearMap.submoduleMap_surjective f S y0
    exact ⟨Submodule.Quotient.mk x, rfl⟩
end Formalism.RepresentationBoundsCohomology.BR
