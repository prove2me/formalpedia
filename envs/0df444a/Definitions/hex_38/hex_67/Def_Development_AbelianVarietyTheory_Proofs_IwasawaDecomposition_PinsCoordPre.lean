-- Prove2me | Definitions.hex_38.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCoordPre
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCoordPre
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:59:16.580725+00:00
-- url     : https://prove2.me/theorems/38670986-8b59-5cc1-a35c-b9087de821a8
-- title:
--   Pins Coord Pre
-- statement:
--   Definitions and structural lemmas for Pins Coord Pre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PinsCoordPre.lean

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardFrameOfDiagonalStages
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.Mem.Col2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.PinsCoord
def PinsP (B : Pre) (pi : B.Word → 𝓞 B.host.E) : Prop :=
  (∀ (a : Fin B.sp.X'.rank) (b : Fin (B.sp.X B.R.m).rank), (a : ℕ) = b →
    B.sp.iX' (B.sp.X'.frame a) = (B.sp.X B.R.m).frame b) ∧ ∀ u, B.cOf u * (pi u : B.host.E) = (pi B.u₀ : B.host.E)
end GlobalTheory.Mem.Col2.PinsCoord


