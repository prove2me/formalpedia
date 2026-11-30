-- Prove2me | Definitions.hex_50.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootProdLinearFactorsStructure
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootProdLinearFactorsStructure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:26:37.820187+00:00
-- url     : https://prove2.me/theorems/502b0be4-7160-590d-8473-23b7510e8cfb
-- title:
--   Adjoin Root Prod Linear Factors Structure
-- statement:
--   Definitions and structural lemmas for Adjoin Root Prod Linear Factors Structure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinRootProdLinearFactorsStructure.lean

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
namespace GlobalTheory.RingFacts
variable {O : Type} [CommRing O] {S : Type} [Fintype S] [DecidableEq S]
end GlobalTheory.RingFacts


