-- Prove2me | solution 1 for GlobalTheory.Harm.exists_colAct_basePoly_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:43:02.514501+00:00
-- url     : https://prove2.me/submissions/fd15378d-98a2-4cc9-9706-67db7e756895

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Theorems.hex_65.hex_a8.Thm_GlobalTheory_Harm_exists_colAct_minorProd_eq
import Theorems.hex_c6.hex_54.Thm_GlobalTheory_Harm_isPerp_base
import Theorems.hex_eb.hex_cc.Thm_GlobalTheory_Harm_linearIndependent_baseCovec
import Theorems.hex_77.hex_95.Thm_GlobalTheory_Harm_linearIndependent_baseVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K : Type*} [Field K] {T κ : Type*} [Fintype T] {p q n : ℕ}
variable (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
namespace GlobalTheory.Harm
theorem _root_.solution {ε : T → Fin p → Fin n → K} {φ : T → Fin q → Fin n → K}
    (hε : ∀ t, LinearIndependent K (ε t)) (hφ : ∀ t, LinearIndependent K (φ t))
    (hp : IsPerp ε φ) :
    ∃ g : T → GL (Fin n) K, colAct K T p q (Fin n) g (basePoly K h c c') = minorProd c c' ε φ :=
  exists_colAct_minorProd_eq c c' (fun _ => linearIndependent_baseCovec h) hε
    (fun _ => linearIndependent_baseVec h) hφ (isPerp_base K T h) hp
end GlobalTheory.Harm
