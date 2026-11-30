-- Prove2me | Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:58:01.365118+00:00
-- url     : https://prove2.me/theorems/1c09ba1c-fcf0-504d-8e84-94fb9512d32c
-- title:
--   Mem Integers Of Mem Int Ad
-- statement:
--   Definitions and structural lemmas for Mem Integers Of Mem Int Ad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.Tau
namespace TraceIntegralityAlt
def evalAt {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    Formalism.MainNotions.S.Af F →+* v.adicCompletion F where
  toFun a := a v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
section Tens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F E) in

def trT : E ⊗[F] Formalism.MainNotions.S.Af F →ₗ[F] Formalism.MainNotions.S.Af F :=
  TensorProduct.lift ((LinearMap.lsmul F (Formalism.MainNotions.S.Af F)).comp (Algebra.trace F E))
end Tens
section Lat
variable (I : Formalism.MainNotions.S.AutInst)
end Lat
end TraceIntegralityAlt
end Formalism.L2.SG.Pf.Tau


