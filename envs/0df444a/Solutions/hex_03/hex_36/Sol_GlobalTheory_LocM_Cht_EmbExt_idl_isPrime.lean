-- Prove2me | solution 1 for GlobalTheory.LocM.Cht.EmbExt.idl_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T14:18:28.652911+00:00
-- url     : https://prove2.me/submissions/c7cf4076-18b4-493d-aaf8-031a5d445796

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_e4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartEmbeddingHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.EmbExt
namespace GlobalTheory.LocM.Cht.EmbExt
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (A : ValuationSubring Ω) :
    (idl F A).IsPrime := by
  unfold idl; infer_instance
end GlobalTheory.LocM.Cht.EmbExt
