-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SquareRootCount.rootSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:45.613736+00:00
-- url     : https://prove2.me/submissions/1ef50829-c3fa-41f0-ba0d-18da7087b61c

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountEqCardZmod
import Theorems.hex_47.hex_b6.Thm_GlobalTheory_CompanionTheory_SquareRootCount_geom_addChar
import Theorems.hex_43.hex_17.Thm_GlobalTheory_CompanionTheory_SquareRootCount_count_periodic
import Theorems.hex_95.hex_ab.Thm_GlobalTheory_CompanionTheory_SquareRootCount_sum_coprime_eq
import Theorems.hex_4d.hex_ce.Thm_GlobalTheory_CompanionTheory_SquareRootCount_addCharAt_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareRootCount
namespace GlobalTheory.CompanionTheory.SquareRootCount
theorem _root_.solution (n : ℤ) {d : ℕ} (hd : 0 < d) :
    rootSum n d
      = (d : ℂ) * ∑ e ∈ d.divisors, (ArithmeticFunction.moebius (d / e) : ℂ) * (rootCount n e : ℂ) := by
  have hinner : ∀ x : ℕ, ∑ r ∈ (range d).filter (fun r : ℕ => Nat.Coprime r d),
      addCharAt d ((r : ℤ) * ((x : ℤ) ^ 2 - n))
      = ∑ g ∈ d.divisors, (ArithmeticFunction.moebius g : ℂ) *
          (if ((d / g : ℕ) : ℤ) ∣ (x : ℤ) ^ 2 - n then ((d / g : ℕ) : ℂ) else 0) := by
    intro x
    rw [sum_coprime_eq hd]
    refine sum_congr rfl fun g hg => ?_
    have hgd : g ∣ d := Nat.dvd_of_mem_divisors hg
    have hg0 : 0 < g := Nat.pos_of_mem_divisors hg
    have he : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hgd) hg0
    congr 1
    rw [← geom_addChar he]
    refine sum_congr rfl fun r _ => ?_
    conv_lhs => rw [← Nat.mul_div_cancel' hgd]
    rw [← addCharAt_mul hg0 he]
    congr 1
    push_cast
    ring
  unfold rootSum
  simp_rw [hinner]
  rw [sum_comm]
  rw [← Nat.sum_div_divisors d (fun e => (ArithmeticFunction.moebius (d / e) : ℂ) * (rootCount n e : ℂ)), mul_sum]
  refine sum_congr rfl fun g hg => ?_
  have hgd : g ∣ d := Nat.dvd_of_mem_divisors hg
  have hg0 : 0 < g := Nat.pos_of_mem_divisors hg
  have he : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hgd) hg0
  rw [← mul_sum, Nat.div_div_self hgd hd.ne']
  have hcount : ∑ x ∈ range d, (if ((d / g : ℕ) : ℤ) ∣ (x : ℤ) ^ 2 - n then ((d / g : ℕ) : ℂ) else 0)
      = ((d / g : ℕ) : ℂ) * ((g : ℂ) * (rootCount n (d / g) : ℂ)) := by
    have hc := count_periodic n (d / g) g
    rw [Nat.div_mul_cancel hgd] at hc
    rw [← sum_filter, sum_const, nsmul_eq_mul, hc]
    push_cast
    ring
  rw [hcount]
  have hdc : (d : ℂ) = ((d / g : ℕ) : ℂ) * (g : ℂ) := by
    exact_mod_cast (Nat.div_mul_cancel hgd).symm
  rw [hdc]
  ring
end GlobalTheory.CompanionTheory.SquareRootCount
