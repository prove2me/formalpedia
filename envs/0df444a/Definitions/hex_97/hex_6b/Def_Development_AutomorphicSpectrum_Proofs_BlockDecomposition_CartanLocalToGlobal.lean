-- Prove2me | Definitions.hex_97.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CartanLocalToGlobal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CartanLocalToGlobal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:59:39.292375+00:00
-- url     : https://prove2.me/theorems/976b2648-c543-4210-a28c-2d9275647ab9
-- title:
--   Cartan Local To Global
-- statement:
--   Definitions and structural lemmas for Cartan Local To Global, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CartanLocalToGlobal.lean

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
namespace GlobalTheory.CompanionTheory.LinRedFactor
open GlobalTheory.LinRed
variable {n : ℕ}
def Good (G : Set (Matrix (Fin n) (Fin n) ℂ)) (U g : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ k ∈ maxCpt G, ∃ s ∈ G, g = k * s ∧ (Uᴴ * s * U).BlockTriangular id
end GlobalTheory.CompanionTheory.LinRedFactor


