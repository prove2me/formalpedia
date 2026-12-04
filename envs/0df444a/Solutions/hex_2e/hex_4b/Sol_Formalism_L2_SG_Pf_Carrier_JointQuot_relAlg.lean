-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointQuot.relAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:28:01.479503+00:00
-- url     : https://prove2.me/submissions/88f33c4f-73dd-454e-8060-dedf5293ae25

import Mathlib
import Definitions.hex_1e.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuot
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_a0.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotRel
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
variable {r : ℕ}
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
theorem _root_.solution (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (π : Fin (r + 1) → Fin (r + 1)) (hπ : ∀ a, π (π a) = a)
    (hP1 : ∀ c b, Z c b ≠ 0 ↔ c = π b)
    (hP2 : ∀ k : Fin r, ((π k.succ).val + 1 = (π k.castSucc).val ∧
        Z (π k.succ) k.succ = - Z (π k.castSucc) k.castSucc) ∨ (π k.castSucc).val < (π k.succ).val)
    (m U : Fin r → Fin (r + 1) → ℂ)
    (hA : ∀ a b, (∑ c : Fin r, if c.castSucc < a then conj (m c a) * Z c.castSucc b else 0) =
      ∑ c : Fin r, if c.castSucc < b then U c b * Z a c.castSucc else 0) :
    ∑ k : Fin r, (U k k.succ).re = - ∑ k : Fin r, (m k k.succ).re := by
  have hπinj : Function.Injective π := Function.Involutive.injective hπ
  have hZ0 : ∀ c b, c ≠ π b → Z c b = 0 := fun c b h => by
    by_contra h'
    exact h ((hP1 c b).1 h')
  have hzne : ∀ b, Z (π b) b ≠ 0 := fun b => (hP1 _ b).2 rfl
  have hcond : ∀ k : Fin r, (π k.succ).val + 1 = (π k.castSucc).val → (π k.succ).val < r :=
    fun k h => by have := (π k.castSucc).isLt; omega
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : Fin r → Fin r, ∀ k, ψ k =
      if h : (π k.succ).val + 1 = (π k.castSucc).val then ⟨(π k.succ).val, hcond k h⟩ else k :=
    ⟨_, fun k => rfl⟩

  have hR1 : ∀ k : Fin r, (∑ c : Fin r, if c.castSucc < π k.castSucc then
        conj (m c (π k.castSucc)) * Z c.castSucc k.succ else 0) =
      U k k.succ * Z (π k.castSucc) k.castSucc := by
    intro k
    rw [hA, Finset.sum_eq_single k]
    · rw [if_pos (Fin.castSucc_lt_succ : k.castSucc < k.succ)]
    · intro c _ hck
      split_ifs
      · rw [hZ0 _ _ (fun e => hck (Fin.castSucc_injective r (hπinj e).symm)), mul_zero]
      · rfl
    · intro h
      exact absurd (Finset.mem_univ k) h

  have hR2 : ∀ j : Fin r, (∑ c : Fin r, if c.castSucc < π j.castSucc then
        U c (π j.castSucc) * Z j.succ c.castSucc else 0) =
      conj (m j j.succ) * Z j.castSucc (π j.castSucc) := by
    intro j
    rw [← hA, Finset.sum_eq_single j]
    · rw [if_pos (Fin.castSucc_lt_succ : j.castSucc < j.succ)]
    · intro c _ hcj
      split_ifs
      · rw [hZ0 _ _ (by rw [hπ]; exact fun e => hcj (Fin.castSucc_injective r e)), mul_zero]
      · rfl
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hψ : Function.Involutive ψ := by
    intro k
    by_cases h : (π k.succ).val + 1 = (π k.castSucc).val
    · obtain ⟨j, hjv⟩ : ∃ j : Fin r, j.val = (π k.succ).val := ⟨⟨_, hcond k h⟩, rfl⟩
      have hψk : ψ k = j := by
        rw [hψdef, dif_pos h]
        exact Fin.ext hjv.symm
      have hjc : j.castSucc = π k.succ := Fin.ext (by rw [Fin.coe_castSucc, hjv])
      have hjs : j.succ = π k.castSucc := Fin.ext (by rw [Fin.val_succ, hjv]; exact h)
      have h' : (π j.succ).val + 1 = (π j.castSucc).val := by
        rw [hjs, hjc, hπ, hπ, Fin.coe_castSucc, Fin.val_succ]
      rw [hψk, hψdef, dif_pos h']
      apply Fin.ext
      show (π j.succ).val = k.val
      rw [hjs, hπ, Fin.coe_castSucc]
    · have hψk : ψ k = k := by rw [hψdef, dif_neg h]
      rw [hψk, hψk]
  have hterm : ∀ k : Fin r, (U k k.succ).re = -(m (ψ k) (ψ k).succ).re := by
    intro k
    by_cases h : (π k.succ).val + 1 = (π k.castSucc).val
    · obtain ⟨j, hjv⟩ : ∃ j : Fin r, j.val = (π k.succ).val := ⟨⟨_, hcond k h⟩, rfl⟩
      have hψk : ψ k = j := by
        rw [hψdef, dif_pos h]
        exact Fin.ext hjv.symm
      have hjc : j.castSucc = π k.succ := Fin.ext (by rw [Fin.coe_castSucc, hjv])
      have hjs : j.succ = π k.castSucc := Fin.ext (by rw [Fin.val_succ, hjv]; exact h)
      have hz : Z (π k.succ) k.succ = - Z (π k.castSucc) k.castSucc := by
        rcases hP2 k with ⟨_, hz⟩ | hlt
        · exact hz
        · omega
      have hlt1 : π k.succ < π k.castSucc := Fin.lt_iff_val_lt_val.2 (by omega)
      have eL : (∑ c : Fin r, if c.castSucc < π k.castSucc then
          conj (m c (π k.castSucc)) * Z c.castSucc k.succ else 0) =
          conj (m j j.succ) * Z (π k.succ) k.succ := by
        rw [Finset.sum_eq_single j]
        · rw [hjs, hjc, if_pos hlt1]
        · intro c _ hcj
          split_ifs
          · rw [hZ0 _ _ (fun e => hcj (Fin.castSucc_injective r (e.trans hjc.symm))), mul_zero]
          · rfl
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have key := eL.symm.trans (hR1 k)
      rw [hz] at key
      have hU : U k k.succ = -conj (m j j.succ) := by
        apply mul_right_cancel₀ (hzne k.castSucc)
        rw [← key]
        ring
      rw [hψk, hU, Complex.neg_re, Complex.conj_re]
    · have hlt : (π k.castSucc).val < (π k.succ).val := by
        rcases hP2 k with ⟨h', _⟩ | hlt
        · exact absurd h' h
        · exact hlt
      have hψk : ψ k = k := by rw [hψdef, dif_neg h]
      have eL : (∑ c : Fin r, if c.castSucc < π k.castSucc then
          conj (m c (π k.castSucc)) * Z c.castSucc k.succ else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => by
          split_ifs with hc
          · rw [hZ0 _ _ (fun e => by rw [e, Fin.lt_iff_val_lt_val] at hc; omega), mul_zero]
          · rfl
      have hU : U k k.succ = 0 := by
        have key := eL.symm.trans (hR1 k)
        exact (mul_eq_zero.1 key.symm).resolve_right (hzne _)
      have eR2 : (∑ c : Fin r, if c.castSucc < π k.castSucc then
          U c (π k.castSucc) * Z k.succ c.castSucc else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => by
          split_ifs with hc
          · rw [hZ0 _ _ (fun e => by
                have e2 := congrArg π e
                rw [hπ] at e2
                rw [← e2, Fin.lt_iff_val_lt_val] at hc
                omega), mul_zero]
          · rfl
      have hm : conj (m k k.succ) = 0 := by
        have key := eR2.symm.trans (hR2 k)
        exact (mul_eq_zero.1 key.symm).resolve_right ((hP1 _ _).2 (hπ _).symm)
      have hre : (m k k.succ).re = 0 := by rw [← Complex.conj_re, hm, Complex.zero_re]
      rw [hψk, hU, Complex.zero_re, hre, neg_zero]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp (Function.Involutive.toPerm ψ hψ) (fun j => (m j j.succ).re)
end Formalism.L2.SG.Pf.Carrier.JointQuot
