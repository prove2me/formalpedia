-- Prove2me | solution 1 for GlobalTheory.ConstHT.omega_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:31:34.913132+00:00
-- url     : https://prove2.me/submissions/a50f372a-3ece-44c0-ba0b-7e19e63b0f3c

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_a3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantPDivGroupOmegaTrivialHodgeTateBasis
import Theorems.hex_94.hex_a5.Thm_GlobalTheory_ConstHT_isIntegrallyClosedIn_of_integers
import Theorems.hex_63.hex_ff.Thm_GlobalTheory_ConstHT_cot_eq_zero_of_equiv
import Theorems.hex_03.hex_d8.Thm_GlobalTheory_ConstHT_level_span
import Theorems.hex_aa.hex_86.Thm_GlobalTheory_ConstHT_level_indep
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.ConstHT
open GlobalTheory.PDivLat
namespace GlobalTheory.ConstHT
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O] [IsLocalRing O], v.Integers O → ∀ G : PDivGroup p O, IsConst G → Subsingleton G.omega ∧ ∀ (h : ℕ) (b : Module.Basis (Fin h) ℤ_[p] G.Tate), Function.Bijective (Fintype.linearCombination O fun i => hodgeTate G (b i)) := by
  intro p _ C _ _ _ v O _ _ _ _ _ _ hv G hG
  haveI := isIntegrallyClosedIn_of_integers hv
  refine ⟨⟨fun x y => Subtype.ext (funext fun n => ?_)⟩, fun h b => ?_⟩
  · obtain ⟨e⟩ := hG n
    rw [cot_eq_zero_of_equiv e (x.1 n), cot_eq_zero_of_equiv e (y.1 n)]
  set Φ := Fintype.linearCombination O fun i => hodgeTate G (b i) with hΦ
  have hval : ∀ c n, (Φ c).1 n = ∑ i, c i • (hodgeTate G (b i)).1 n := fun c n => by
    rw [hΦ, Fintype.linearCombination_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
  have hsmod : ∀ (n : ℕ) (x y : O),
      x ≡ y [SMOD (Ideal.span {(p : O)} ^ n • ⊤ : Submodule O O)] ↔ (p : O) ^ n ∣ x - y :=
    fun n x y => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    funext i
    refine IsHausdorff.haus' (I := Ideal.span {(p : O)}) (c i) fun n => (hsmod n _ _).2 ?_
    rw [sub_zero]
    exact level_indep p C O G hG h b n c (by rw [← hval, hc]; rfl) i
  · intro w
    choose c hc using fun n => level_span p C O G hG h b n (w.1 n)
    have hcompat : ∀ n i, (p : O) ^ n ∣ c (n + 1) i - c n i := fun n =>
      level_indep p C O G hG h b n _ (by
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
        rw [sub_eq_zero, hc n, ← w.2 n, ← hc (n + 1), map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, (hodgeTate G (b i)).2 n])
    have hL : ∀ i, ∃ L : O, ∀ n, (p : O) ^ n ∣ c n i - L := fun i => by
      obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : O)}) (fun n => c n i)
        fun {m n} hmn => by
          induction n, hmn using Nat.le_induction with
          | base => exact SModEq.refl _
          | succ n hmn ih =>
            exact ih.trans ((hsmod m _ _).2 (dvd_sub_comm.1
              ((pow_dvd_pow _ hmn).trans (hcompat n i))))
      exact ⟨L, fun n => (hsmod n _ _).1 (hL n)⟩
    choose L hL using hL
    refine ⟨L, Subtype.ext (funext fun n => ?_)⟩
    change (Φ L).1 n = w.1 n
    rw [hval, ← hc n, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨d, hd⟩ := hL i n
    rw [← sub_smul, show L i - c n i = -((p : O) ^ n * d) by rw [← hd]; ring, neg_smul, mul_smul,
      G.dual.pow_smul_cot n, neg_zero]
end GlobalTheory.ConstHT
