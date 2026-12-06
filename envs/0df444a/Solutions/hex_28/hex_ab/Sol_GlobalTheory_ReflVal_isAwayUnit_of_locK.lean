-- Prove2me | solution 1 for GlobalTheory.ReflVal.isAwayUnit_of_locK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:59:41.931308+00:00
-- url     : https://prove2.me/submissions/e3bf50eb-840d-4a21-b8fc-83bc756a3c1f

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxRealStatement
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_24.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulPowIntegral
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_bb.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameCharStatement
import Definitions.hex_e5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEpsilonFactorTameFiniteOrderTwistStatement
import Definitions.hex_72.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodNuValuesTwistOnlyRamifiedEqOneStatement
import Definitions.hex_32.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistAndNuRamifiedPlaceDegreeOneExponentTwoStatement
import Definitions.hex_66.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistOnlyRamifiedPlacePrimeResidueDvdNormStatement
import Definitions.hex_d3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReflectionOfFunctionalEquation
import Theorems.hex_ff.hex_87.Thm_GlobalTheory_ReflVal_locK_pow_eq_one
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e2.hex_73.Thm_GlobalTheory_CharOrderFin_locK_pow_eq_one
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_9f.hex_81.Thm_GlobalTheory_Square_isAwayUnit_closure
import Theorems.hex_e9.hex_11.Thm_GlobalTheory_TameTwistEps_locK_pow_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open GlobalTheory GlobalTheory.ReflVal
open Formalism.L2.Host (unif atFin)
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.ReflVal
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] (σ : K →+* ℂ) {ξ : HChar E} {N : ℕ}
    (hN : 0 < N) (hf : ξ.OrderDvd N) (w : HeightOneSpectrum (𝓞 E)) (y : Eˣ) {g : K} (hg : σ g = ((ξ.locK w y : ℂˣ) : ℂ))
    {m : ℕ} (hm : 0 < m) : GlobalTheory.Square.IsAwayUnit m g := by
  refine (GlobalTheory.Square.isAwayUnit_closure K m hm).1 g N hN (σ.injective ?_)
  rw [map_pow, hg, locK_pow_eq_one hf, map_one]
end GlobalTheory.ReflVal
