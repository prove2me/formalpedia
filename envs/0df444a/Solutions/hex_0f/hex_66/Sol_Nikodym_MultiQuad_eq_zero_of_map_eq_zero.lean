-- Prove2me | solution 1 for Nikodym.MultiQuad.eq_zero_of_map_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:13:59.969941+00:00
-- url     : https://prove2.me/submissions/890ee7b5-a44f-4119-b35e-42e9c19ae5aa

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Theorems.hex_e5.hex_08.Thm_Nikodym_MultiQuad_nm_eq_normInt
import Theorems.hex_83.hex_9d.Thm_Nikodym_MultiQuad_normInt_eq_prod
import Theorems.hex_e7.hex_44.Thm_Nikodym_MultiQuad_dvd_nm
import Theorems.hex_bc.hex_ce.Thm_Nikodym_MultiQuad_charP_of_card_prime
import Theorems.hex_ee.hex_ba.Thm_Nikodym_MultiQuad_conj_injective
import Theorems.hex_95.hex_93.Thm_Nikodym_MultiQuad_emb_conj
import Theorems.hex_60.hex_86.Thm_Nikodym_MultiQuad_emb_one_injective


set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) (φ : Order r →+* F) {x : Order r} (hx : φ x = 0)
    (hsmall : ∏ ε : Fin m → ℤˣ, |emb r ε x| < Fintype.card F) : x = 0 := by
  haveI := charP_of_card_prime hp
  have hnm : φ (nm r x) = 0 := by
    obtain ⟨y, hy⟩ := dvd_nm r x
    rw [hy, map_mul, hx, zero_mul]
  rw [nm_eq_normInt hr1 hsq hcop x, map_intCast] at hnm
  have hdvd : (Fintype.card F : ℤ) ∣ normInt hr1 hsq hcop x :=
    (CharP.intCast_eq_zero_iff F _ _).1 hnm
  have habs : |normInt hr1 hsq hcop x| < Fintype.card F := by
    have h : ((|normInt hr1 hsq hcop x| : ℤ) : ℝ) < Fintype.card F := by
      rw [Int.cast_abs, normInt_eq_prod hr1 hsq hcop, abs_prod]
      exact hsmall
    exact_mod_cast h
  have hN : normInt hr1 hsq hcop x = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
  have hprod : ∏ ε : Fin m → ℤˣ, emb r ε x = 0 := by
    rw [← normInt_eq_prod hr1 hsq hcop, hN, Int.cast_zero]
  obtain ⟨ε, -, hε⟩ := prod_eq_zero_iff.1 hprod
  rw [emb_conj] at hε
  have h0 : conj r ε x = 0 := emb_one_injective hr1 hsq hcop (hε.trans (map_zero _).symm)
  exact conj_injective r ε (h0.trans (map_zero _).symm)
end Nikodym.MultiQuad
