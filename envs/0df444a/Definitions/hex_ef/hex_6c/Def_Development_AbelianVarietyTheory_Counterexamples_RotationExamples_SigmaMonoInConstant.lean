-- Prove2me | Definitions.hex_ef.hex_6c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SigmaMonoInConstant
-- name    : Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SigmaMonoInConstant
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:32:20.803251+00:00
-- url     : https://prove2.me/theorems/ef6cb71e-f951-46c7-84ce-7b2d24c0bf4c
-- title:
--   Sigma Mono In Constant
-- statement:
--   Definitions and structural lemmas for Sigma Mono In Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/SigmaMonoInConstant.lean

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_16.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FpTiedIffExistsLeafFP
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
namespace GlobalTheory.FinitePlacesProbe
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
def LocalAt (O : FunData K Df) (t : Bs.Tup) (w : HeightOneSpectrum (𝓞 K)) (δ : ℤ) : Prop :=
  Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (matLat (O.vmu t) (Df.Mt t)) ≤
    Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Formalism.HermitianLatticesTheory.idealSmul
      (((w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (-δ) : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) O.M)
end GlobalTheory.FinitePlacesProbe


