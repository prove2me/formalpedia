-- Prove2me | solution 1 for GlobalTheory.T.commute_unitaryArchimedeanPoints_distinct_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:54:00.424488+00:00
-- url     : https://prove2.me/submissions/b9dbcbd0-6a7c-4415-a8b1-a6e52b1840c6

import Mathlib
import Definitions.hex_8e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteUnitaryArchimedeanPointsDistinctPlaces
import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_b2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteUnitaryArchimedeanPointsDistinctPlacesStatement
import Theorems.hex_d2.hex_be.Thm_GlobalTheory_UnitaryBC_embU_commute


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (τ τ' : E →+* ℂ), InfinitePlace.mk τ ≠ InfinitePlace.mk τ' → ∀ x ∈ embU n τ, ∀ y ∈ embU n τ', Commute x y := by
  first | exact @GlobalTheory.UnitaryBC.embU_commute | exact GlobalTheory.UnitaryBC.embU_commute | (intros; apply GlobalTheory.UnitaryBC.embU_commute <;> assumption)
end _root_.GlobalTheory.T
