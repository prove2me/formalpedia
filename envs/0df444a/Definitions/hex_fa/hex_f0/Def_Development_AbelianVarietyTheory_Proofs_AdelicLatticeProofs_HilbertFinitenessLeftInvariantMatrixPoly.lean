-- Prove2me | Definitions.hex_fa.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HilbertFinitenessLeftInvariantMatrixPoly
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HilbertFinitenessLeftInvariantMatrixPoly
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:07:35.399889+00:00
-- url     : https://prove2.me/theorems/faf00a34-c551-406b-8594-1b4e8cd5ebe2
-- title:
--   Hilbert Finiteness Left Invariant Matrix Poly
-- statement:
--   Definitions and structural lemmas for Hilbert Finiteness Left Invariant Matrix Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HilbertFinitenessLeftInvariantMatrixPoly.lean

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
namespace GlobalTheory.ClassFin.HilbertFin
open MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.ClassFin.HilbertFin


