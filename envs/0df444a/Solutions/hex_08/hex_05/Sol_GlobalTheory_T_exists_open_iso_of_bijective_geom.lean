-- Prove2me | solution 1 for GlobalTheory.T.exists_open_iso_of_bijective_geom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:28:57.248231+00:00
-- url     : https://prove2.me/submissions/e085a58c-3743-4263-ba8d-17ca071aee9e

import Mathlib
import Definitions.hex_d7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeom
import Mathlib
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeomStatement
import Theorems.hex_58.hex_65.Thm_GlobalTheory_isIso_restrict_of_bijective_geomPts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [CharZero K] (X T : Scheme.{0}) [IsIntegral X] [IsIntegral T] (f : X ⟶ T) (q : T ⟶ Spec (.of K)), LocallyOfFiniteType f → LocallyQuasiFinite f → IsSeparated f → QuasiCompact f → (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T), ∃! x : Spec (.of Ω) ⟶ X, x ≫ f = t) → ∃ U : T.Opens, Nonempty U ∧ IsIso (f ∣_ U) := by
  first | exact @GlobalTheory.isIso_restrict_of_bijective_geomPts | exact GlobalTheory.isIso_restrict_of_bijective_geomPts | (intros; apply GlobalTheory.isIso_restrict_of_bijective_geomPts <;> assumption)
end _root_.GlobalTheory.T
