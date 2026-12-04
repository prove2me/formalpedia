-- Prove2me | Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:52:55.503245+00:00
-- url     : https://prove2.me/theorems/483459fa-5803-5308-8a95-0c514dd15e9f
-- title:
--   Exists Lim Hom
-- statement:
--   Definitions and structural lemmas for Exists Lim Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLimHom.lean

import Definitions.hex_6b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulSubEqZeroOfSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
namespace GlobalTheory.CompanionTheory.ContUniv
section Lim
variable {T : Type} [CommRing T] (ϖ : T)
def Tends (x : ℕ → T) (L : T) : Prop := ∀ k, ∃ M, ∀ m, M ≤ m → x m - L ∈ Ideal.span {ϖ ^ k}
variable {ϖ}
end Lim
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.CompanionTheory.ContUniv


