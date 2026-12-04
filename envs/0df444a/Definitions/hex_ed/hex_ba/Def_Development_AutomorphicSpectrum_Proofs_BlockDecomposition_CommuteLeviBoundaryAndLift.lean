-- Prove2me | Definitions.hex_ed.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteLeviBoundaryAndLift
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteLeviBoundaryAndLift
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T16:42:46.898718+00:00
-- url     : https://prove2.me/theorems/edba6ac4-5433-5546-b45e-4153a7c15e4e
-- title:
--   Commute Levi Boundary And Lift
-- statement:
--   Definitions and structural lemmas for Commute Levi Boundary And Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteLeviBoundaryAndLift.lean

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_39.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSum
import Definitions.hex_55.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CenterActionCommutesLeviDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace GlobalTheory.CompanionTheory.PairMult.CapProdProof
open Formalism.REAL (GlRel qdet)
open CompanionTheory.D.LK (Pos)
open GlobalTheory.CompanionTheory.RgCOBlock (fa fb sz)
variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
def wL {V : Type} [AddCommGroup V] [Module ℂ V] (s : Bool) (w : Pos n → V) (l : Lt n) : V :=
  (1 / 2 : ℂ) • (if l.1 || s then w l.2 else -w l.2)
end GlobalTheory.CompanionTheory.PairMult.CapProdProof


