-- Prove2me | Definitions.hex_18.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:43:42.463382+00:00
-- url     : https://prove2.me/theorems/187fc33a-56b8-5fb4-811c-7da7ff17e03c
-- title:
--   Iwasawa Decomposition Statement
-- statement:
--   Definitions and structural lemmas for Iwasawa Decomposition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaDecompositionStatement.lean

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.CompanionTheory.Jp.Iw
section Ops
variable {O L ι : Type} [CommRing O] [Field L] [Algebra O L] [Fintype ι] [DecidableEq ι]
def admitted (O : Type) [CommRing O] [Algebra O L] (T : Finset ι) (k : GL ι L) : Prop :=
  (∃ κ : GL ι O, Matrix.GeneralLinearGroup.map (algebraMap O L) κ = k) ∧
    ∀ v : ι → L, (∀ i ∈ T, v i = 0) → v ᵥ* k.1 = v
end Ops
end GlobalTheory.CompanionTheory.Jp.Iw
end


