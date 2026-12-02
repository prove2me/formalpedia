-- Prove2me | solution 1 for GlobalTheory.T.exists_preservesFilteredColimits_iso_on_finiteType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:36:52.6782+00:00
-- url     : https://prove2.me/submissions/face21d6-051f-4f48-ab2c-3358a5339c28

import Mathlib
import Definitions.hex_60.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreservesFilteredColimitsIsoOnFiniteType
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_ca.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreservesFilteredColimitsIsoOnFiniteTypeStatement
import Theorems.hex_6c.hex_c0.Thm_GlobalTheory_FinExt_exists_preservesFilteredColimits_isIso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (𝒜 : Type 2) [Category.{1} 𝒜] [HasColimitsOfSize.{1, 1} 𝒜] (M : CommRingCat.{0} ⥤ 𝒜), ∃ (N : CommRingCat.{0} ⥤ 𝒜) (ε : N ⟶ M), PreservesFilteredColimitsOfSize.{0, 0} N ∧ ∀ A : CommRingCat.{0}, Algebra.FiniteType ℤ A → IsIso (ε.app A) := by
  first
  | exact @GlobalTheory.FinExt.exists_preservesFilteredColimits_isIso
  | exact GlobalTheory.FinExt.exists_preservesFilteredColimits_isIso
  | (intros; apply GlobalTheory.FinExt.exists_preservesFilteredColimits_isIso <;> assumption)
end _root_.GlobalTheory.T
