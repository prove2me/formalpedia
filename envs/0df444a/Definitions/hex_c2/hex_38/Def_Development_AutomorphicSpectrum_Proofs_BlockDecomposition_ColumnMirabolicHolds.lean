-- Prove2me | Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T15:50:41.141275+00:00
-- url     : https://prove2.me/theorems/c2387029-1692-56ea-929e-446078a445d8
-- title:
--   Column Mirabolic Holds
-- statement:
--   Definitions and structural lemmas for Column Mirabolic Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.JSBound
section Algebra
variable {F : Type} [Field F] {n : ℕ}
def extM {k : ℕ} (n : ℕ) (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if h : (i : ℕ) < k + 1 ∧ (j : ℕ) < k + 1 then t ⟨i, h.1⟩ ⟨j, h.2⟩
    else (1 : Matrix (Fin n) (Fin n) F) i j
end Algebra
section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
end Local
end GlobalTheory.CompanionTheory.JSBound
end


