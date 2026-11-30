-- Prove2me | Definitions.hex_07.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerTriangularGLComplexInduction
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerTriangularGLComplexInduction
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:40:42.160886+00:00
-- url     : https://prove2.me/theorems/07cccb07-24a8-4969-ba5c-1ca892672fba
-- title:
--   Lower Triangular GLComplex Induction
-- statement:
--   Definitions and structural lemmas for Lower Triangular GLComplex Induction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowerTriangularGLComplexInduction.lean

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
namespace GlobalTheory
noncomputable def LowerGen.offDiagSupport {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ M p.1 p.2 ≠ 0
end GlobalTheory


