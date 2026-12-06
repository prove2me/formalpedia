-- Prove2me | solution 1 for GlobalTheory.T.unramifiedBaseChange_eq_of_satake_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:00:25.842235+00:00
-- url     : https://prove2.me/submissions/f43d48ad-ef53-41ac-b2f4-849c7c6e8f89

import Mathlib
import Definitions.hex_e8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedBaseChangeEqOfSatakeEq
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedBaseChangeEqOfSatakeEqStatement
import Theorems.hex_66.hex_e7.Thm_Formalism_UG_Final_DosetIndMem
import Theorems.hex_84.hex_31.Thm_GlobalTheory_InertThetaCompare_anti_getD
import Theorems.hex_77.hex_d1.Thm_GlobalTheory_InertThetaCompare_cnt_self
import Theorems.hex_58.hex_40.Thm_GlobalTheory_InertThetaCompare_eq_of_getD
import Theorems.hex_92.hex_53.Thm_GlobalTheory_InertThetaCompare_eq_of_tails
import Theorems.hex_b1.hex_5a.Thm_GlobalTheory_InertThetaCompare_exists_diag
import Theorems.hex_b7.hex_3b.Thm_GlobalTheory_InertThetaCompare_finite_cnt
import Theorems.hex_58.hex_d5.Thm_GlobalTheory_InertThetaCompare_satU_labInd
import Theorems.hex_59.hex_6d.Thm_GlobalTheory_InertThetaCompare_tail_of_cnt
import Theorems.hex_d6.hex_14.Thm_GlobalTheory_LFun_Orbit_coeff_coact
import Theorems.hex_47.hex_27.Thm_GlobalTheory_LFun_Orbit_getD_lab
import Theorems.hex_88.hex_08.Thm_GlobalTheory_LFun_Orbit_good_lab
import Theorems.hex_1d.hex_dd.Thm_GlobalTheory_LFun_Orbit_labInd_eq_dosetInd
import Theorems.hex_c5.hex_0c.Thm_GlobalTheory_LFun_Orbit_tail_nonpos
import Theorems.hex_f6.hex_36.Thm_GlobalTheory_LFun_Orbit_weylConj_act
import Theorems.hex_f7.hex_74.Thm_GlobalTheory_LFun_satU_of_weylConj
import Theorems.hex_3a.hex_61.Thm_GlobalTheory_LFun_weylConj_of_dosetInd
import Theorems.hex_46.hex_0e.Thm_GlobalTheory_LGrp_bcParam_of_weylConj
import Theorems.hex_5e.hex_a9.Thm_GlobalTheory_SatBcInj_dom_single
import Theorems.hex_ca.hex_df.Thm_GlobalTheory_SatBcInj_eq_zero_of_triangular
import Theorems.hex_1b.hex_23.Thm_GlobalTheory_SatBcInj_ne_zero_of_symJ
import Theorems.hex_54.hex_28.Thm_GlobalTheory_SatBcInj_sum_symJ
import Theorems.hex_96.hex_a4.Thm_GlobalTheory_SatBcInj_symJ_coact
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.SatBcInj
open Formalism.UG GlobalTheory.InertThetaCompare GlobalTheory.LFun.Orbit Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke.InertPlaceSetting (labInd)
open GlobalTheory.LGrp (WeylConjU bcParam bcParam_of_weylConj)
variable {m : ℕ}
section Local
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n q : ℕ} {ϖ : L}
  [CompleteSpace L]
theorem ne_zero_of_dosetInd (hU : IsUnramInv ϖ σ q) (α : Fin (n / 2) → ℂˣ) (α₀ : Fin (n / 2) → ℂ)
    (h : ∀ (d : Fin n → ℤ) (t : GU σ n), Antitone d → t.1.1 = Matrix.diagonal (fun i => ϖ ^ d i) →
      SatU ϖ q (dosetInd ℂ (KU σ n) t) (fun i => (α i : ℂ)) = SatU ϖ q (dosetInd ℂ (KU σ n) t) α₀)
    (i : Fin (n / 2)) : α₀ i ≠ 0 := by
  classical
  have hq : (q : ℂ) ≠ 0 := by
    have := hU.2.2.2.2.2.1
    exact_mod_cast (by omega : q ≠ 0)
  let x : (Fin (n / 2) → ℤ) → ℂ := fun a => ∏ i, (q : ℂ) ^ (-(a i) * ((n : ℤ) - 1 - 2 * (i.val : ℤ)))
  have hx : ∀ a, x a ≠ 0 := fun a => Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ hq
  have hex : ∀ d : Fin (n / 2) → ℤ, ∃ c : (Fin (n / 2) → ℤ) →₀ ℂ, Dom d →
      ∀ a, c a = x a * cnt σ n ϖ (lab n d) a := fun d => by
    by_cases hd : Dom d
    · exact ⟨Finsupp.ofSupportFinite (fun a => x a * cnt σ n ϖ (lab n d) a)
        ((finite_cnt hU (good_lab hd)).subset fun a ha h0 => ha (by simp [h0])), fun _ _ => rfl⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose c hc using hex
  have hevJ : ∀ d, Dom d → ∀ γ : Fin (n / 2) → ℂ,
      evJ (c d) γ = SatU ϖ q (labInd σ n ϖ (lab n d)) γ := fun d hd γ => by
    rw [satU_labInd hU (good_lab hd), finsum_eq_sum_of_support_subset (s := (c d).support), evJ]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hc d hd, Finset.prod_mul_distrib]
      simp only [monoJ, x]
      ring
    · intro a ha
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hc d hd]
      exact mul_ne_zero (hx a) (right_ne_zero_of_mul ha)
  have hcoef : ∀ d, Dom d → ∀ w a, c d (coact w a) = c d a := fun d hd w a => by
    refine coeff_coact (fun γ => ?_) a
    obtain ⟨t, ht⟩ := exists_diag hU (good_lab hd)
    change evJ (c d) (fun i => ((act w γ i : ℂˣ) : ℂ)) = evJ (c d) (fun i => (γ i : ℂ))
    rw [hevJ d hd, hevJ d hd, labInd_eq_dosetInd ht]
    exact (GlobalTheory.LFun.satU_of_weylConj hU (Final.DosetIndMem _ _ _ _) (weylConj_act w γ)).symm
  have hJ : ∀ d, Dom d → evJ (c d) α₀ = evJ (c d) (fun i => (α i : ℂ)) := fun d hd => by
    obtain ⟨t, ht⟩ := exists_diag hU (good_lab hd)
    rw [hevJ d hd, hevJ d hd, labInd_eq_dosetInd ht]
    exact (h _ t (anti_getD (good_lab hd).1 (good_lab hd).2.1) ht).symm
  let T : (Fin (n / 2) → ℤ) → Fin n → ℤ := fun d k => ∑ i ∈ Finset.Ici k, (lab n d).getD i.1 0
  have h2 := eq_zero_of_triangular (fun d => (-∑ k, T d k).toNat) c hcoef (fun d hd => ?_)
    (fun d a hd ha h0 => ?_) (fun a => symJ a α₀ - symJ a fun j => (α j : ℂ))
    (fun w a => by simp only [symJ_coact]) (fun d hd => ?_)
  · have hi0 : 0 < n / 2 := Nat.pos_of_ne_zero fun h0 => (h0 ▸ i).elim0
    refine ne_zero_of_symJ α α₀ ⟨0, hi0⟩ (fun k => sub_eq_zero.1 (h2 _ (dom_single _ rfl k))) i
  · have := cnt_self hU (good_lab hd)
    rw [getD_lab] at this
    rw [hc d hd]
    exact mul_ne_zero (hx d) (by exact_mod_cast this)
  · rw [hc d hd] at h0
    have h1 : ∀ k, T d k ≤ T a k := tail_of_cnt hU (good_lab ha) (good_lab hd) (by
      rw [getD_lab]; exact_mod_cast right_ne_zero_of_mul h0)
    have h2 : ∑ k, T a k ≤ 0 := Finset.sum_nonpos fun k _ => tail_nonpos (good_lab ha) k
    rcases (Finset.sum_le_sum (s := Finset.univ) fun k _ => h1 k).eq_or_lt with e | e
    · have h3 := eq_of_tails fun k => (Finset.sum_eq_sum_iff_of_le fun k _ => h1 k).1 e k (Finset.mem_univ k)
      rw [← getD_lab a, ← getD_lab d, eq_of_getD (good_lab hd).1 (good_lab ha).1 (congrFun h3)]
      exact Or.inl rfl
    · exact Or.inr (by omega)
  · simp only [mul_sub, Finset.sum_sub_distrib, sum_symJ (hcoef d hd), hJ d hd, sub_self]
end Local
end GlobalTheory.SatBcInj
end
end
section
noncomputable section
namespace GlobalTheory.SatBcInj
open Formalism.UG GlobalTheory.InertThetaCompare GlobalTheory.LFun.Orbit Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke.InertPlaceSetting (labInd)
open GlobalTheory.LGrp (WeylConjU bcParam bcParam_of_weylConj)
variable {m : ℕ}
section Local
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n q : ℕ} {ϖ : L}
  [CompleteSpace L]
theorem bcParam_eq_ubc_of_satU_eq : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L]
    (ϖ : L) (σ : L →+* L) (q n : ℕ), Formalism.UG.IsUnramInv ϖ σ q → ∀ (α : Fin (n / 2) → ℂˣ) (α₀ : Fin (n / 2) → ℂ),
    (∀ (d : Fin n → ℤ) (t : Formalism.UG.GU σ n), Antitone d → t.1.1 = Matrix.diagonal (fun i => ϖ ^ d i) →
      Formalism.UG.SatU ϖ q (Formalism.UG.dosetInd ℂ (Formalism.UG.KU σ n) t) (fun i => (α i : ℂ)) =
        Formalism.UG.SatU ϖ q (Formalism.UG.dosetInd ℂ (Formalism.UG.KU σ n) t) α₀) →
    (GlobalTheory.LGrp.bcParam n α).map (fun a : ℂˣ => (a : ℂ)) = ubc n (Finset.univ.val.map α₀) := by
  intro L _ _ _ ϖ σ q n hU α α₀ h
  let β : Fin (n / 2) → ℂˣ := fun i => Units.mk0 (α₀ i) (ne_zero_of_dosetInd hU α α₀ h i)
  have hβ : (fun i => ((β i : ℂˣ) : ℂ)) = α₀ := funext fun i => Units.val_mk0 _
  have e : bcParam n α = bcParam n β :=
    bcParam_of_weylConj (GlobalTheory.LFun.weylConj_of_dosetInd hU (by rw [hβ]; exact h))
  rw [e, bcParam, ubc]
  simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, Units.val_inv_eq_inv_val, Multiset.map_replicate,
    Units.val_one]
  rw [← hβ]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · rw [h2, if_neg (Nat.not_odd_iff.2 h2)]; rfl
  · rw [h2, if_pos (Nat.odd_iff.2 h2)]; rfl
end Local
end GlobalTheory.SatBcInj
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q n : ℕ), Formalism.UG.IsUnramInv ϖ σ q → ∀ (α : Fin (n / 2) → ℂˣ) (α₀ : Fin (n / 2) → ℂ), (∀ (d : Fin n → ℤ) (t : Formalism.UG.GU σ n), Antitone d → t.1.1 = Matrix.diagonal (fun i => ϖ ^ d i) → Formalism.UG.SatU ϖ q (Formalism.UG.dosetInd ℂ (Formalism.UG.KU σ n) t) (fun i => (α i : ℂ)) = Formalism.UG.SatU ϖ q (Formalism.UG.dosetInd ℂ (Formalism.UG.KU σ n) t) α₀) → (GlobalTheory.LGrp.bcParam n α).map (fun a : ℂˣ => (a : ℂ)) = ubc n (Finset.univ.val.map α₀) := by
  first | exact @GlobalTheory.SatBcInj.bcParam_eq_ubc_of_satU_eq | exact GlobalTheory.SatBcInj.bcParam_eq_ubc_of_satU_eq | (intros; apply GlobalTheory.SatBcInj.bcParam_eq_ubc_of_satU_eq <;> assumption)
