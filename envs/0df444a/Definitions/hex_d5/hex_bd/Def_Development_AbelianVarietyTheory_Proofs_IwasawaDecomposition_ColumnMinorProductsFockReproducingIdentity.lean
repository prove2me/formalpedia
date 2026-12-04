-- Prove2me | Definitions.hex_d5.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnMinorProductsFockReproducingIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnMinorProductsFockReproducingIdentity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:22:30.330534+00:00
-- url     : https://prove2.me/theorems/d5bd8b03-7338-5c4a-8193-b94d953cb97a
-- title:
--   Column Minor Products Fock Reproducing Identity
-- statement:
--   Definitions and structural lemmas for Column Minor Products Fock Reproducing Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnMinorProductsFockReproducingIdentity.lean

import Mathlib
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncreasingRowChoicePerColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace GlobalTheory.WeylReproducing
open Formalism.GradedWeylDivisibility GlobalTheory.WeylMinorDual
end GlobalTheory.WeylReproducing


