-- Prove2me | solution 1 for GlobalTheory.Ex.twist_tx_nest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:58:18.174128+00:00
-- url     : https://prove2.me/submissions/c39130fd-2451-4fb5-a324-af886715d5f9

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_59.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationSeriesTermsNestStatement
import Definitions.hex_fe.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTxNest
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_Ex_TwNest_Mult_mul
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_ff.hex_f9.Thm_GlobalTheory_Ex_TwNest_qEq_of_twRel
import Theorems.hex_10.hex_14.Thm_GlobalTheory_Ex_TwNest_tx_of_qEq
import Theorems.hex_4a.hex_91.Thm_GlobalTheory_Ex_TwNest_qEq_pow
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_e4.hex_73.Thm_GlobalTheory_Ex_existsUnique_twRel
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_75.hex_22.Thm_GlobalTheory_T_degenerationSeriesTerms_nest
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex
open TwNest
namespace GlobalTheory.Ex
theorem _root_.solution : ∀ (C : Type) [NormedField C] (N : NumD C) (La : Type) [AddCommGroup La] (q : ∀ n : ℕ, La → N.QT n), (∀ n, 0 < n → ∀ a b, N.QEq (q n a * q n b) (q n (a + b))) → (∀ n m, 0 < n → 0 < m → ∀ a (p : N.QT n), p.1.1 = (q (n * m) a).1.1 → p.1.2 = (q (n * m) a).1.2 ^ m → N.QEq p (q n a)) → ∀ (k : ℕ) (β : N.Form k) (u : Cˣ) (r : ℕ → Cˣ), Roots u r → ∀ (n m : ℕ), Odd n → Odd m → ∀ (x : La) (p'' : (N.twist β u).QT ((n * m) ^ 2)) (p : (N.twist β u).QT (m ^ 2)), TwRel β u (r ((n * m) ^ 2)) (q _ (n • x)) p'' → TwRel β u (r (m ^ 2)) (q _ x) p → (N.twist β u).tx (n * m) p'' = (N.twist β u).tx m p := by
  intro C _ N La _ q hadd htow k β u r hr n m hn hm x p'' p h'' h
  have hK : (n * m) ^ 2 = m ^ 2 * n ^ 2 := by ring
  have hm2 : 0 < m ^ 2 := pow_pos hm.pos 2
  have hn2 : 0 < n ^ 2 := pow_pos hn.pos 2
  have hK0 : 0 < (n * m) ^ 2 := pow_pos (hn.mul hm).pos 2
  have hρ : r ((n * m) ^ 2) ^ (n ^ 2) = r (m ^ 2) := by rw [hK]; exact hr.2 _ _ hm2 hn2
  have htow' : ∀ K, K = m ^ 2 * n ^ 2 → ∀ p : N.QT (m ^ 2), p.1.1 = (q K x).1.1 → p.1.2 = (q K x).1.2 ^ (n ^ 2) →
      N.QEq p (q (m ^ 2) x) := by
    rintro _ rfl; exact htow _ _ hm2 hn2 x
  set Y := q ((n * m) ^ 2) x with hY
  obtain ⟨P, hP, -⟩ := existsUnique_twRel β u _ (hr.pow hK0) Y
  have hPm : Mult β u (fun w => r ((n * m) ^ 2) ^ β.be Y.1.1.toAdd w) Y.1.2 P.1.2 := hP.2
  let Y' : N.QT (m ^ 2) := ⟨(Y.1.1, Y.1.2 ^ (n ^ 2)), by
    change (Y.1.2 ^ (n ^ 2)) ^ (m ^ 2) = _
    rw [← pow_mul, ← mul_pow n m 2]; exact Y.2⟩
  let P' : (N.twist β u).QT (m ^ 2) := ⟨(P.1.1, P.1.2 ^ (n ^ 2)), by
    change (P.1.2 ^ (n ^ 2)) ^ (m ^ 2) = _
    rw [← pow_mul, ← mul_pow n m 2]; exact P.2⟩
  have t1 : TwRel β u (r (m ^ 2)) Y' P' := ⟨hP.1, (hPm.pow (n ^ 2)).1, fun w => ((hPm.pow (n ^ 2)).2 w).trans (by
    change (Y.1.2 ^ (n ^ 2)).s w * (_ ^ β.be Y.1.1.toAdd w) ^ (n ^ 2) = (Y.1.2 ^ (n ^ 2)).s w * _ ^ β.be Y.1.1.toAdd w
    rw [← hρ, ← zpow_natCast (_ ^ β.be _ _), ← zpow_natCast (r _), ← zpow_mul, ← zpow_mul, mul_comm (β.be _ _)])⟩
  have t2 : TwRel β u (r ((n * m) ^ 2)) (Y ^ n) (P ^ n) := ⟨congrArg (fun y : Multiplicative N.X => y ^ n) hP.1,
    (hPm.pow n).1, fun w => ((hPm.pow n).2 w).trans (by
      change _ = (Y.1.2 ^ n).s w * _ ^ β.be (n • Y.1.1.toAdd) w
      rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, mul_comm (n : ℤ), zpow_mul, zpow_natCast])⟩
  have e1 : N.QEq Y' (q (m ^ 2) x) := htow' _ hK Y' rfl rfl
  have e2 : N.QEq (Y ^ n) (q ((n * m) ^ 2) (n • x)) := by
    have := qEq_pow N (q ((n * m) ^ 2)) (hadd _ hK0) x (n - 1)
    rwa [Nat.sub_add_cancel hn.pos] at this
  rw [tx_of_qEq _ (hn.mul hm) (qEq_of_twRel (hr.pow hK0) t2 h'' e2), tx_of_qEq _ hm (qEq_of_twRel (hr.pow hm2) t1 h e1)]
  refine tsum_congr fun χ => GlobalTheory.T.degenerationSeriesTerms_nest C _ n m hn hm (P ^ n) P' rfl ?_ χ
  change P.1.2 ^ (n ^ 2) = (P.1.2 ^ n) ^ n
  rw [← pow_mul, sq n]
end GlobalTheory.Ex
