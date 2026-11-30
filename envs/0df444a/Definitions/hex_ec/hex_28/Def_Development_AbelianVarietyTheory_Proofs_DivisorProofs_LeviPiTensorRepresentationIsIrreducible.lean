-- Prove2me | Definitions.hex_ec.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviPiTensorRepresentationIsIrreducible
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviPiTensorRepresentationIsIrreducible
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:27:01.33518+00:00
-- url     : https://prove2.me/theorems/ec287059-d09f-5538-bad3-cb261ea3f0c3
-- title:
--   Levi Pi Tensor Representation Is Irreducible
-- statement:
--   Definitions and structural lemmas for Levi Pi Tensor Representation Is Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviPiTensorRepresentationIsIrreducible.lean

import Mathlib
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_ef.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTensorBlockExt
import Definitions.hex_48.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SpanRangeEqTopOfIsIrreducible
import Definitions.hex_44.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleOuterTprod
import Definitions.hex_e1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.DIV GlobalTheory.HcIrr
namespace GlobalTheory.HcIrr
section General
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)]
end General
end GlobalTheory.HcIrr


