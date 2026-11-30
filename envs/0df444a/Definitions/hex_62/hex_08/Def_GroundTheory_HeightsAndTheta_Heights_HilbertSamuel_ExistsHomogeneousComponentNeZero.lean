-- Prove2me | Definitions.hex_62.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsHomogeneousComponentNeZero
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsHomogeneousComponentNeZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:04:57.358556+00:00
-- url     : https://prove2.me/theorems/62086ab1-1e79-5012-89bd-0ee4ff140f76
-- title:
--   Exists Homogeneous Component Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Homogeneous Component Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean

import Mathlib
import Definitions.hex_e7.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegreArith
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ProjAvoidingForm
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def segreSub : MvPolynomial (Ix ((k : K) → ι k)) ℤ →ₐ[ℤ] MRing ι :=
  aeval fun p => ∏ k, X ⟨k, p.2 k⟩
variable {Ω : Type} [Field Ω]
variable [CharZero Ω]
section Blocks
variable [DecidableEq K]
def blockW (k : K) : (Σ k, ι k) → ℕ := fun p => if p.1 = k then 1 else 0
end Blocks
end
end ProjAvoidingForm
end GroundTheory.Heights₂.Heights.HilbertSamuel


