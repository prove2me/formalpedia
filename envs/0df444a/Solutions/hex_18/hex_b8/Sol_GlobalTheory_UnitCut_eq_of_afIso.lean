-- Prove2me | solution 1 for GlobalTheory.UnitCut.eq_of_afIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:06:18.095493+00:00
-- url     : https://prove2.me/submissions/463b0ac8-1637-44b4-acd6-874aab03dc1c

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_b7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OpenCharacterEqOneOfIntegralUnitOneAtRamified
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff
import Theorems.hex_91.hex_14.Thm_GlobalTheory_Mem_Col2_mem_suppAt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnitCut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.Mem.Col2 (afIso mem_rInt_iff mem_suppAt_iff)
namespace GlobalTheory.UnitCut
theorem _root_.solution {y y' : (AfE F E)ˣ} (h : ∀ P, afIso F E (y : AfE F E) P = afIso F E (y' : AfE F E) P) : y = y' :=
  Units.ext ((afIso F E).injective (FiniteAdeleRing.ext _ h))
end GlobalTheory.UnitCut
