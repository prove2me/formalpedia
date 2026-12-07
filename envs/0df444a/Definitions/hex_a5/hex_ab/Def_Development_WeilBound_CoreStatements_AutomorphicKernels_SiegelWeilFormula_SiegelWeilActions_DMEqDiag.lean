-- Prove2me | Definitions.hex_a5.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_DMEqDiag
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_DMEqDiag
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:40:14.45267+00:00
-- url     : https://prove2.me/theorems/a5ab081e-299b-517c-adfd-e71a2da1acb3
-- title:
--   DMEq Diag
-- statement:
--   Definitions and structural lemmas for DMEq Diag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/DMEqDiag.lean

import Definitions.hex_a6.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_FrameDil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
namespace PositivityTheory.SiegelWeilFormula.Act.CL
section Alg
variable {R : Type} [CommRing R] {n : ℕ} (i₀ : Fin n)
def dg (x y : R) (u : Fin n ⊕ Fin n) : R := if u = Sum.inl i₀ then x else if u = Sum.inr i₀ then y else 1
def wM (a b : R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  1 - Matrix.single (Sum.inl i₀) (Sum.inl i₀) 1 - Matrix.single (Sum.inr i₀) (Sum.inr i₀) 1 +
    Matrix.single (Sum.inl i₀) (Sum.inr i₀) a + Matrix.single (Sum.inr i₀) (Sum.inl i₀) b
end Alg
end PositivityTheory.SiegelWeilFormula.Act.CL
end


