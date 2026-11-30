-- Prove2me | solution 1 for GlobalTheory.Cris.ExpBij.dpow_mem_dpFil_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:43:11.657234+00:00
-- url     : https://prove2.me/submissions/c70fa921-2f61-46b7-9354-67d8d1fb18bc

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Theorems.hex_e7.hex_f2.Thm_GlobalTheory_Cris_ExpBij_dpFil_anti
import Theorems.hex_9b.hex_e8.Thm_GlobalTheory_Cris_ExpBij_mem_dpFil_zero
import Theorems.hex_1e.hex_b2.Thm_GlobalTheory_Cris_ExpBij_mul_mem_dpFil
import Theorems.hex_16.hex_97.Thm_GlobalTheory_Cris_ExpBij_pow_mem_dpFil
import Theorems.hex_ee.hex_23.Thm_GlobalTheory_Cris_ExpBij_dpow_mem_dpFil
import Theorems.hex_5e.hex_8b.Thm_GlobalTheory_Cris_ExpBij_dpFil_le
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ExpBij
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)
set_option autoImplicit false
open DividedPowers
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)
namespace GlobalTheory.Cris.ExpBij
namespace _root_.GlobalTheory.Cris.ExpBij
theorem _root_.solution {m : ℕ} (hm : 1 ≤ m) {a : B}
    (ha : a ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ m) (n : ℕ) :
    δ.dpow n a ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ (n * m) := by
  have hgen : ∀ l : List (ℕ × B), (∀ p ∈ l, p.2 ∈ J) → ∀ n,
      δ.dpow n (l.map fun p ↦ δ.dpow p.1 p.2).prod ∈
        _root_.GlobalTheory.Cris.ExpBij.dpFil δ (n * (l.map Prod.fst).sum) := by
    intro l
    induction l with
    | nil =>
      intro _ n
      simp only [List.map_nil, List.sum_nil, mul_zero]
      exact _root_.GlobalTheory.Cris.ExpBij.mem_dpFil_zero δ _
    | cons p l ih =>
      intro hl n
      have hp : p.2 ∈ J := hl p List.mem_cons_self
      have hl' : ∀ q ∈ l, q.2 ∈ J := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      by_cases hk : p.1 = 0
      · rw [hk, δ.dpow_zero hp, one_mul, zero_add]
        exact ih hl' n
      · rw [mul_comm (δ.dpow p.1 p.2), δ.dpow_mul (δ.dpow_mem hk hp), δ.dpow_comp hk hp]
        have hy : (l.map fun q ↦ δ.dpow q.1 q.2).prod ∈
            _root_.GlobalTheory.Cris.ExpBij.dpFil δ (l.map Prod.fst).sum :=
          Ideal.subset_span ⟨l, hl', le_rfl, rfl⟩
        have h1 := _root_.GlobalTheory.Cris.ExpBij.pow_mem_dpFil δ hy n
        have h2 : (↑(n.uniformBell p.1) : B) * δ.dpow (n * p.1) p.2 ∈
            _root_.GlobalTheory.Cris.ExpBij.dpFil δ (n * p.1) :=
          Ideal.mul_mem_left _ _ (_root_.GlobalTheory.Cris.ExpBij.dpow_mem_dpFil δ hp _)
        have h3 := _root_.GlobalTheory.Cris.ExpBij.mul_mem_dpFil δ h1 h2
        rw [show n * (p.1 + (l.map Prod.fst).sum) = n * (l.map Prod.fst).sum + n * p.1 by ring]
        exact h3
  have hJ : ∀ x ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ m, x ∈ J :=
    fun x hx => _root_.GlobalTheory.Cris.ExpBij.dpFil_le δ hm hx
  revert n
  unfold _root_.GlobalTheory.Cris.ExpBij.dpFil at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, hs, rfl⟩ := hx
    intro n
    exact _root_.GlobalTheory.Cris.ExpBij.dpFil_anti δ (Nat.mul_le_mul_left n hs) (hgen l hl n)
  | zero =>
    intro n
    rcases n with _ | n
    · rw [zero_mul]
      exact _root_.GlobalTheory.Cris.ExpBij.mem_dpFil_zero δ _
    · rw [δ.dpow_eval_zero (Nat.succ_ne_zero n)]
      exact zero_mem _
  | add x y hx hy ihx ihy =>
    intro n
    rw [δ.dpow_add (hJ x hx) (hJ y hy)]
    refine Ideal.sum_mem _ fun k hk => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hk
    rw [← hsum, add_mul]
    exact _root_.GlobalTheory.Cris.ExpBij.mul_mem_dpFil δ (ihx k.1) (ihy k.2)
  | smul b x hx ihx =>
    intro n
    rw [smul_eq_mul, δ.dpow_mul (hJ x hx)]
    exact Ideal.mul_mem_left _ _ (ihx n)
end _root_.GlobalTheory.Cris.ExpBij
end GlobalTheory.Cris.ExpBij
