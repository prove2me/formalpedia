-- Prove2me | solution 1 for GlobalTheory.TamCnt.locCount_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:41:08.956637+00:00
-- url     : https://prove2.me/submissions/f0610d8b-51fc-4eee-9d18-d2814d7e9673

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCongruenceSubgroupEqLocalStatement
import Definitions.hex_65.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexLocalCongruenceEqAbsNormPowStatement
import Definitions.hex_52.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCountRecursion
import Theorems.hex_31.hex_07.Thm_GlobalTheory_T_relIndex_congruence_subgroup_eq_local
import Theorems.hex_c7.hex_7a.Thm_GlobalTheory_T_relIndex_local_congruence_eq_absNorm_pow
import Theorems.hex_12.hex_b0.Thm_GlobalTheory_TamCnt_congG_anti
import Theorems.hex_18.hex_58.Thm_GlobalTheory_TamCnt_congG_le_stabG
import Theorems.hex_37.hex_9a.Thm_GlobalTheory_TamCnt_locCount_eq_relIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
namespace GlobalTheory.TamCnt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)), 2 ≤ r → Unr E → SelfDualLat G Λ → ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (k : ℕ), 1 ≤ k → locCount (IsCMField.complexConj E).toAlgHom Gᵀ Λ v (k + 1) = locCount (IsCMField.complexConj E).toAlgHom Gᵀ Λ v k * Ideal.absNorm v.asIdeal ^ (r ^ 2 - 1) := by
  intro E _ _ _ r G Λ hr hU hS v k hk
  have h := Subgroup.relIndex_mul_relIndex _ _ _
    (GlobalTheory.TamCnt.congG_anti (IsCMField.complexConj E).toAlgHom Gᵀ Λ v k)
    (GlobalTheory.TamCnt.congG_le_stabG (IsCMField.complexConj E).toAlgHom Gᵀ Λ v k)
  rw [GlobalTheory.TamCnt.locCount_eq_relIndex, GlobalTheory.TamCnt.locCount_eq_relIndex, ← h,
    GlobalTheory.T.relIndex_congruence_subgroup_eq_local _ _ _ _ _ _ v k, GlobalTheory.T.relIndex_local_congruence_eq_absNorm_pow E r G Λ hr hU hS v k hk, mul_comm]
end GlobalTheory.TamCnt
