-- Prove2me | Definitions.hex_ef.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_MuLine
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_MuLine
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:45:58.410152+00:00
-- url     : https://prove2.me/theorems/ef3d49b7-a2e0-5998-b7d1-bc4d63d1c502
-- title:
--   Mu Line
-- statement:
--   Definitions and structural lemmas for Mu Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PlueckerCoordinates/MuLine.lean

import Mathlib
import Definitions.hex_e8.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_IsHodgeFibrePt
import Definitions.hex_0c.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_FlagLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.LineFlag
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open scoped Matrix
section Values
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ωf : Type} [Field Ωf]
end Values
section LineValues
end LineValues
section MuModel
def muVec (z : (Σ _ : Unit, Fin 2) → ℂ) : (Σ k : MuBlocks DL, ιMu PL k) → ℂ
  | ⟨Sum.inl _, i⟩ => z ⟨(), i⟩
  | ⟨Sum.inr (Sum.inl τ), m⟩ => if (show Fin (PL.M τ (jIdx DL)) from m).val = 0 then 1 else 0
  | ⟨Sum.inr (Sum.inr _), _⟩ => 1
end MuModel
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.LineFlag


