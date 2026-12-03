-- Prove2me | solution 1 for GlobalTheory.BasePrimes.prod_absNorm_divs_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:10:09.02875+00:00
-- url     : https://prove2.me/submissions/b958911d-51bf-45db-9b67-1426f762efc3

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
open GlobalTheory GlobalTheory.BasePrimes
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.BasePrimes
theorem _root_.solution {a : 𝓞 E} (ha : a ≠ 0) :
    ∏ P ∈ divs a, Ideal.absNorm P.asIdeal ∣ Ideal.absNorm (Ideal.span {a}) := by
  rw [← map_prod]
  apply map_dvd
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro P _ Q _ hPQ
    exact (HeightOneSpectrum.isCoprime_of_ne P Q hPQ)
  · intro P hP
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact (mem_divs ha P).1 hP
end GlobalTheory.BasePrimes
