-- Prove2me | Definitions.hex_bc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixHomRepresentationCocycleRationalContinuous
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixHomRepresentationCocycleRationalContinuous
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:54:07.029841+00:00
-- url     : https://prove2.me/theorems/bcadc56a-70d2-5050-94e1-b5d84e82e21a
-- title:
--   Matrix Hom Representation Cocycle Rational Continuous
-- statement:
--   Definitions and structural lemmas for Matrix Hom Representation Cocycle Rational Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MatrixHomRepresentationCocycleRationalContinuous.lean

import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_0d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KroneckerTransposeMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open Matrix
namespace GlobalTheory.PMon
end GlobalTheory.PMon


