-- Prove2me | Definitions.hex_f2.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFibreCardZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFibreCardZero
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T19:15:36.715174+00:00
-- url     : https://prove2.me/theorems/f2ce016a-575b-460f-956e-ba9b62ed2436
-- title:
--   Norm Fibre Card Zero
-- statement:
--   Definitions and structural lemmas for Norm Fibre Card Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormFibreCardZero.lean

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResAlgSplitTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.PfSWUS.Loc GlobalTheory.CompanionTheory.UnrDens
namespace GlobalTheory.CompanionTheory.UnrDens.NormZero
variable {E : Type} [CommRing E] {τ : E →+* E} {q : ℕ} {ε : ℤ}
abbrev Fx (τ : E →+* E) : Type := {a : E // τ a = a}
def zeroFx (τ : E →+* E) : Fx τ := ⟨0, map_zero τ⟩
end GlobalTheory.CompanionTheory.UnrDens.NormZero


