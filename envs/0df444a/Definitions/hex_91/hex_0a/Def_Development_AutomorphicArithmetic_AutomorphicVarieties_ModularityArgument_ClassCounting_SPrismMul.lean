-- Prove2me | Definitions.hex_91.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SPrismMul
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SPrismMul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:47:08.41182+00:00
-- url     : https://prove2.me/theorems/910added-4c12-5ba8-b226-15e004ff687b
-- title:
--   SPrism Mul
-- statement:
--   Definitions and structural lemmas for SPrism Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/SPrismMul.lean

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_64.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LeftMultiplication_Lmul
import Definitions.hex_86.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TupleChainBoundaryFormula
import Definitions.hex_8f.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ConeHomotopyBoundaryFormula
import Definitions.hex_41.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LeftMulChainChainHomotopic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.KL UpperTheory.V.ZK
namespace UpperTheory.V.ZK.PM
variable (A : Type) [CommRing A] {G : Type} [Group G]
noncomputable def sec (G : Type) [Group G] (m : ℕ) : Ch A G m →ₗ[A] Ch A G (m + 1) :=
  Finsupp.lmapDomain A A fun g => Fin.partialProd g
end UpperTheory.V.ZK.PM


