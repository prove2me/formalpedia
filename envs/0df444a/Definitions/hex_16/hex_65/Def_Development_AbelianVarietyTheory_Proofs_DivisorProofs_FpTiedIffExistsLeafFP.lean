-- Prove2me | Definitions.hex_16.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FpTiedIffExistsLeafFP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FpTiedIffExistsLeafFP
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:30:54.843452+00:00
-- url     : https://prove2.me/theorems/1665f451-be27-41f5-90ea-7121b5acc92c
-- title:
--   Fp Tied Iff Exists Leaf FP
-- statement:
--   Definitions and structural lemmas for Fp Tied Iff Exists Leaf FP, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FpTiedIffExistsLeafFP.lean

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_7e.hex_c1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledValuationFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix nonZeroDivisors
noncomputable section
namespace GlobalTheory.FinitePlacesCompare
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.ScaledValuationFormula
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
def withLoss (O : FunData K Df) (T : Finset (HeightOneSpectrum (𝓞 K))) (δ : HeightOneSpectrum (𝓞 K) → ℤ) :
    FunData K Df := { O with Tf := T, dF := δ }
end GlobalTheory.FinitePlacesCompare


