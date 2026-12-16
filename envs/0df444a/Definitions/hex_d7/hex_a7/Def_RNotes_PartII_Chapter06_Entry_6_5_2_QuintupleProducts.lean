-- Prove2me | Definitions.hex_d7.hex_a7.Def_RNotes_PartII_Chapter06_Entry_6_5_2_QuintupleProducts
-- name    : RNotes_PartII_Chapter06_Entry_6_5_2_QuintupleProducts
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:58:43.612473+00:00
-- url     : https://prove2.me/theorems/d7a778a0-c280-5f58-b982-d133c5f49738
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_5_2_QuintupleProducts
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_5_2_QuintupleProducts` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_5_2_QuintupleProducts of the rnote repository at ff7e780a.

import Definitions.hex_54.hex_46.Def_RNotes_PartII_Chapter06_Entry_6_5_2
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_cd.hex_c4.Def_RNotes_Upstream_QuintupleProduct

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Product normalizations for Entry 6.5.2

Andrews--Berndt Part II, printed pp. 137--139, PDF pp. 145--147,
identities (6.5.7)--(6.5.10). Splitting the odd product into four residue
classes and pairing opposite signs gives the two quintuple-product
specializations. Every step is multiplicative, with no cancellation of
infinite products.
-/
namespace RNotes.PartII.Chapter06.Entry_6_5_2_QuintupleProducts
open RNotes

private theorem norm_pow_lt (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖q^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

/-- Two even/odd splittings partition the odd positive exponents modulo eight. -/
theorem odd_product_split (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q (q^2) =
      qPochhammerInfinity q (q^8)*qPochhammerInfinity (q^3) (q^8)*
      qPochhammerInfinity (q^5) (q^8)*qPochhammerInfinity (q^7) (q^8) := by
  have h2 := norm_pow_lt q hq 2 (by decide)
  have h4 := norm_pow_lt q hq 4 (by decide)
  have hs := qPochhammerInfinity_even_odd q (q^2) h2
  have hs1 := qPochhammerInfinity_even_odd q (q^4) h4
  have hs3 := qPochhammerInfinity_even_odd (q^3) (q^4) h4
  norm_num [← pow_mul, ← pow_succ, ← pow_succ', ← pow_add] at hs hs1 hs3
  rw [hs, hs1, hs3]
  ring

/-- Pairing positive and negative factors doubles both exponents. -/
private theorem pair_power (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInfinity (q^n) (q^8)*qPochhammerInfinity (-(q^n)) (q^8) =
      qPochhammerInfinity (q^(n*2)) (q^16) := by
  simpa only [← pow_mul] using
    qPochhammerInfinity_mul_neg (q^n) (q^8) (norm_pow_lt q hq 8 (by decide))

/-- The first theta numerator is the Chan-form quintuple product at
`(Q,z)=(q⁸,q⁻¹)`, obtained by pairing residues three and five. -/
theorem first_product_bridge (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qPochhammerInfinity q (q^2)*ramanujanTheta (q^5) (q^3) =
      Upstream.quintupleTheoremProduct (q^8) q⁻¹ := by
  have h8 := norm_pow_lt q hq 8 (by decide)
  have ht := ramanujanTheta_eq_thetaProduct (q^5) (q^3)
    (pow_ne_zero _ hq0) (pow_ne_zero _ hq0)
    (by simpa only [← pow_add] using h8)
  simp only [ramanujanThetaProduct, ← pow_add] at ht
  have hp := Upstream.quintupleTheoremProduct_eq_qPochhammer (q^8) q⁻¹ h8
  have he1 : q⁻¹*q^8 = q^7 := by field_simp
  have he2 : (q⁻¹)^2*q^8 = q^6 := by field_simp
  simp only [inv_inv, he1, he2, ← pow_mul, ← pow_add] at hp
  rw [ht, odd_product_split q hq, hp]
  calc
    _ = qPochhammerInfinity q (q^8)*qPochhammerInfinity (q^7) (q^8)*
      (qPochhammerInfinity (q^3) (q^8)*qPochhammerInfinity (-(q^3)) (q^8))*
      (qPochhammerInfinity (q^5) (q^8)*qPochhammerInfinity (-(q^5)) (q^8))*
      qPochhammerInfinity (q^8) (q^8) := by ring
    _ = _ := by rw [pair_power q hq 3, pair_power q hq 5]; ring

/-- The third theta numerator uses `(Q,z)=(q⁸,q⁻³)` and pairs residues
one and seven. The nonzero hypothesis is used only for the reciprocal parameter. -/
theorem third_product_bridge (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qPochhammerInfinity q (q^2)*ramanujanTheta (q^7) q =
      Upstream.quintupleTheoremProduct (q^8) ((q⁻¹)^3) := by
  have h8 := norm_pow_lt q hq 8 (by decide)
  have ht := ramanujanTheta_eq_thetaProduct (q^7) q
    (pow_ne_zero _ hq0) hq0
    (by simpa only [← pow_succ] using h8)
  simp only [ramanujanThetaProduct, ← pow_succ] at ht
  have hp := Upstream.quintupleTheoremProduct_eq_qPochhammer (q^8) ((q⁻¹)^3) h8
  have he1 : (q⁻¹)^3*q^8 = q^5 := by field_simp
  have he2 : ((q⁻¹)^3)^2*q^8 = q^2 := by field_simp
  rw [he1, he2] at hp
  simp only [inv_pow, inv_inv, ← pow_mul, ← pow_add] at hp
  rw [inv_pow]
  rw [ht, odd_product_split q hq, hp]
  calc
    _ = qPochhammerInfinity (q^3) (q^8)*qPochhammerInfinity (q^5) (q^8)*
      (qPochhammerInfinity q (q^8)*qPochhammerInfinity (-q) (q^8))*
      (qPochhammerInfinity (q^7) (q^8)*qPochhammerInfinity (-(q^7)) (q^8))*
      qPochhammerInfinity (q^8) (q^8) := by ring
    _ = _ := by
      rw [show qPochhammerInfinity q (q^8)*qPochhammerInfinity (-q) (q^8) =
        qPochhammerInfinity (q^2) (q^16) by simpa using pair_power q hq 1,
        pair_power q hq 7]
      ring

end RNotes.PartII.Chapter06.Entry_6_5_2_QuintupleProducts


