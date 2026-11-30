-- Prove2me | solution 1 for PI.WGL.LTB.mlift_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:25:26.030874+00:00
-- url     : https://prove2.me/submissions/a82a30ad-cd8b-4e38-8a7a-6e48d28fc71f

import Definitions.hex_e1.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftTupleM
import Definitions.hex_a9.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftTupleB
import Theorems.hex_05.hex_f2.Thm_PI_WGL_LTB_prod_sz
import Theorems.hex_73.hex_5d.Thm_PI_WGL_LTB_count_succ
import Theorems.hex_22.hex_f3.Thm_PI_WGL_LTB_natW_last
import Theorems.hex_cf.hex_5b.Thm_PI_WGL_LTB_natW_add
import Theorems.hex_bf.hex_81.Thm_PI_WGL_LTB_sz_lt
import Theorems.hex_f5.hex_46.Thm_PI_WGL_LTB_lif_std
import Theorems.hex_a9.hex_cf.Thm_PI_WGL_LTB_unl_std
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
noncomputable section
namespace PI.WGL.LTB
open Formalism.BasicNotions Formalism.GradedWeylDivisibility MvPolynomial PI.WGL.LTM
private theorem card_filter_not_mem_sz_eq_succ {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n)
    (hI : Interlace h lam sg) {K : ℕ} (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ n)
    (hsh : shapeDeg sz = sg.natW) (L : Finset (Fin K)) (hL : GoodL h lam sg sz L) (s : Fin n) :
    (Finset.univ.filter fun k => ¬ k ∈ L ∧ sz k = s.1 + 1).card =
      if s.1 + 1 = n then 0 else (aa h lam sg s).toNat := by
  unfold Interlace at hI
  unfold GoodL at hL
  have hs0 := s.2
  have e1 : ((Finset.univ.filter fun k : Fin K => sz k = s.1 + 1).filter fun k => k ∈ L) =
      Finset.univ.filter fun k => k ∈ L ∧ sz k = s.1 + 1 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have e2 : ((Finset.univ.filter fun k : Fin K => sz k = s.1 + 1).filter fun k => ¬ k ∈ L) =
      Finset.univ.filter fun k => ¬ k ∈ L ∧ sz k = s.1 + 1 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have htot : (Finset.univ.filter fun k => k ∈ L ∧ sz k = s.1 + 1).card +
      (Finset.univ.filter fun k => ¬ k ∈ L ∧ sz k = s.1 + 1).card =
      (Finset.univ.filter fun k : Fin K => sz k = s.1 + 1).card := by
    rw [← e1, ← e2]
    first
    | exact Finset.filter_card_add_filter_neg_card_eq_card _
    | exact Finset.card_filter_add_card_filter_not _
  have hc := count_succ sz hsz s
  rw [hsh] at hc
  unfold nuNext at hc
  split_ifs with hs
  · rw [dif_neg (show ¬ (s.1 + 1 < n) by omega)] at hc
    have hlast : sg.natW s = 0 := by
      have e : s = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [e]
      exact natW_last sg (by omega)
    omega
  · have hs' : s.1 + 1 < n := by omega
    have hL1 : s.1 + 1 < N := by omega
    rw [dif_pos hs'] at hc
    have hb : (Finset.univ.filter fun k => k ∈ L ∧ sz k = s.1 + 1).card =
        (lam.w ⟨s.1 + 1, hL1⟩ - sg.w ⟨s.1 + 1, hs'⟩).toNat := by
      have := hL.2 ⟨s.1 + 1, hs'⟩
      rw [if_neg (show ¬ (((⟨s.1 + 1, hs'⟩ : Fin n) : ℕ) = 0) by simp)] at this
      exact this
    have hI1 : lam.w ⟨s.1 + 1, hL1⟩ ≤ sg.w s := (hI s).2
    have hI2 : sg.w ⟨s.1 + 1, hs'⟩ ≤ lam.w ⟨s.1 + 1, hL1⟩ := (hI ⟨s.1 + 1, hs'⟩).1
    have ha : ((sg.natW s : ℕ) : ℤ) + sg.detShift = sg.w s := natW_add sg s
    have hb2 : ((sg.natW ⟨s.1 + 1, hs'⟩ : ℕ) : ℤ) + sg.detShift = sg.w ⟨s.1 + 1, hs'⟩ := natW_add sg _
    have hX := Int.toNat_of_nonneg (sub_nonneg.mpr hI1)
    have hY := Int.toNat_of_nonneg (sub_nonneg.mpr hI2)
    show _ = (sg.w s - lam.w ⟨s.1 + 1, hL1⟩).toNat
    omega
end PI.WGL.LTB
end
end

set_option autoImplicit false
noncomputable section
open PI PI.WGL PI.WGL.LTB
open Formalism.BasicNotions Formalism.GradedWeylDivisibility MvPolynomial PI.WGL.LTM
namespace PI.WGL.LTB
theorem _root_.solution {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n) (hI : Interlace h lam sg)
    {K : ℕ} (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ n) (hsh : shapeDeg sz = sg.natW) (L : Finset (Fin K))
    (hL : GoodL h lam sg sz L) : Mlift h lam sg sz hsz L (stdT sz hsz) = xi ℤ h lam sg := by
  have hL' := hL
  unfold GoodL at hL'
  have hN : ∀ k, sz k + 1 ≤ N := fun k => by have := hsz k; omega
  unfold Mlift xi
  rw [Finset.prod_ite]
  let A : ℕ → MvPolynomial (Fin N × Fin N) ℤ := fun j =>
    if hj : j < n then initMinor ℤ (n := N) (rowsZ h ⟨j, hj⟩) (by show j + 1 ≤ N; omega) else 1
  let B : ℕ → MvPolynomial (Fin N × Fin N) ℤ := fun j =>
    if hj : j ≤ N then lpMinor ℤ (r := N) (n := N) j hj hj else 1
  have hA : ∀ k ∈ Finset.univ.filter (fun k => k ∈ L), lif h (stdT sz hsz k) (hN k) = A (sz k) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk' : sz k < n := sz_lt sg sz hsz hsh k (hL'.1 k hk)
    rw [lif_std h sz hsz k hk' (hN k)]
    have e : A (sz k) = initMinor ℤ (n := N) (rowsZ h ⟨sz k, hk'⟩) (hN k) := dif_pos hk'
    rw [e]
  have hB : ∀ k ∈ Finset.univ.filter (fun k => ¬ k ∈ L),
      unl h (stdT sz hsz k) (by have := hsz k; omega) = B (sz k) := by
    intro k _
    have hk' : sz k ≤ N := by have := hsz k; omega
    rw [unl_std h sz hsz k hk']
    have e : B (sz k) = lpMinor ℤ (r := N) (n := N) (sz k) hk' hk' := dif_pos hk'
    rw [e]
  rw [Finset.prod_congr rfl hA, Finset.prod_congr rfl hB]
  rw [prod_sz sz (Finset.univ.filter fun k => k ∈ L) n
    (fun k hk => sz_lt sg sz hsz hsh k (hL'.1 k (by simpa using hk))) A]
  rw [prod_sz sz (Finset.univ.filter fun k => ¬ k ∈ L) (n + 1) (fun k _ => Nat.lt_succ_of_le (hsz k)) B,
    Finset.prod_range_succ']
  have hB0 : B 0 = 1 := by
    have e : B 0 = lpMinor ℤ (r := N) (n := N) 0 (Nat.zero_le N) (Nat.zero_le N) := dif_pos (Nat.zero_le N)
    rw [e]
    simp [lpMinor]
  rw [hB0, one_pow, mul_one, ← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
  unfold C0
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hi := i.2
  have cL : ((Finset.univ.filter fun k => k ∈ L).filter fun k => sz k = i.1).card =
      if i.1 = 0 then 0 else (bb h lam sg i).toNat := by
    rw [Finset.filter_filter]
    exact hL'.2 i
  have cN : ((Finset.univ.filter fun k => ¬ k ∈ L).filter fun k => sz k = i.1 + 1).card =
      if i.1 + 1 = n then 0 else (aa h lam sg i).toNat := by
    rw [Finset.filter_filter]
    exact card_filter_not_mem_sz_eq_succ h lam sg hI sz hsz hsh L hL i
  have eA : A i.1 = initMinor ℤ (n := N) (rowsZ h i) (by omega) := dif_pos hi
  have eB : B (i.1 + 1) = lpMinor ℤ (r := N) (n := N) (i.1 + 1) (by omega) (by omega) := dif_pos (by omega)
  rw [cL, cN, eA, eB]
  split_ifs <;> ring
end PI.WGL.LTB
