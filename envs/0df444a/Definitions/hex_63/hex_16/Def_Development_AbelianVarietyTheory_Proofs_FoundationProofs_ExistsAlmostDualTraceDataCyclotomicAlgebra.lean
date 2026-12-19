-- Prove2me | Definitions.hex_63.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataCyclotomicAlgebra
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataCyclotomicAlgebra
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T17:56:53.931483+00:00
-- url     : https://prove2.me/theorems/631692d0-de10-5d50-9c99-5c0310bbfdbe
-- title:
--   Exists Almost Dual Trace Data Cyclotomic Algebra
-- statement:
--   Definitions and structural lemmas for Exists Almost Dual Trace Data Cyclotomic Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAlmostDualTraceDataCyclotomicAlgebra.lean

import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_62.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CosetRepresentativeTraceFixedProperties
import Definitions.hex_1b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumMulCosetRepresentativeTraceEq
import Definitions.hex_64.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostPurityOfNormalFiniteIndexSubgroup
import Definitions.hex_49.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalFiniteIndexFixing
import Definitions.hex_95.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataTowerUnionAdjoin
import Definitions.hex_b0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionInvariantRealValuationStatement
import Definitions.hex_2e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemInertiaInvariantsCyclotomicAlgebraIffStatement
import Definitions.hex_76.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxRootFixedFieldInertiaCyclotomicKernelStatement
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.RecOne GlobalTheory.AlmostEt
open scoped Matrix NNReal
namespace GlobalTheory.RecOne.TrCyc
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
def fixSub {l : ℕ} [Fact l.Prime] {A : ValuationSubring Ω} (V : Subgroup (ineCyc l A)) :
    Subalgebra (fixA A) A where
  carrier := {s | ∀ g : V, g • (s : Ω) = s}
  mul_mem' {x y} hx hy g := by
    show g • ((x : Ω) * (y : Ω)) = (x : Ω) * (y : Ω)
    rw [smul_mul', hx g, hy g]
  add_mem' {x y} hx hy g := by
    show g • ((x : Ω) + (y : Ω)) = (x : Ω) + (y : Ω)
    rw [smul_add, hx g, hy g]
  algebraMap_mem' r g := r.2 ((g : ineCyc l A) : G ℚ Ω) (g : ineCyc l A).2.1
end GlobalTheory.RecOne.TrCyc


