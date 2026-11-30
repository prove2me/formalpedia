-- Prove2me | solution 1 for GlobalTheory.Semicont.nonempty_homology_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:09:46.979452+00:00
-- url     : https://prove2.me/submissions/39baf4c2-1b90-4b94-824f-f99b193467fb

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
open CategoryTheory Limits
universe v u₁ u₂
namespace GlobalTheory.Semicont
theorem _root_.solution {R : Type u₁} [Ring R] (S : ShortComplex (ModuleCat.{v} R)) :
    Nonempty (S.homology ≃ₗ[R] (LinearMap.ker S.g.hom ⧸
      (LinearMap.range S.f.hom).submoduleOf (LinearMap.ker S.g.hom))) :=
  ⟨S.moduleCatHomologyIso.toLinearEquiv ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict _ _ _)⟩
end GlobalTheory.Semicont
