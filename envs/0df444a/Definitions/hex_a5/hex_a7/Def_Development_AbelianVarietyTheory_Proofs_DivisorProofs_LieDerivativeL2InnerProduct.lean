-- Prove2me | Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:32:36.104481+00:00
-- url     : https://prove2.me/theorems/a5a70ffe-bbc5-5582-80db-1108fe848f6e
-- title:
--   Lie Derivative L2 Inner Product
-- statement:
--   Definitions and structural lemmas for Lie Derivative L2 Inner Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDerivativeL2InnerProduct.lean

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
namespace GlobalTheory.ExpDeriv
open Filter Topology GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def expGL (X : Lie E a) (t : ℝ) : GL (Fin a) (Cinf E) :=
  (Matrix.isUnit_exp (t • Matrix.of X)).unit
end GlobalTheory.ExpDeriv
namespace GlobalTheory.ExpDeriv
open Filter Topology GlobalTheory.CuspRep
end GlobalTheory.ExpDeriv
end


