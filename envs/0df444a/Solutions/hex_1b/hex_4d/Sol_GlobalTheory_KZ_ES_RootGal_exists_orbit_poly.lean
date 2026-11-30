-- Prove2me | solution 1 for GlobalTheory.KZ.ES.RootGal.exists_orbit_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:59:04.709665+00:00
-- url     : https://prove2.me/submissions/39cf9252-9a36-4b7a-a12e-e3ad075a2d4d

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
import Theorems.hex_2b.hex_3f.Thm_GlobalTheory_KZ_ES_RootGal_mem_levF
import Theorems.hex_02.hex_29.Thm_GlobalTheory_KZ_ES_RootGal_sl_eq_of_map_eq
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES.RootGal
theorem _root_.solution (X : Tower Ω ε) (M₀ M : ℕ) (hM : 0 < M) :
    ∃ B : ℕ, ∀ m : ℕ, 0 < m → ∀ f : X.K, Lev X M f → ∃ Q : Polynomial (levF X M₀), Q.Monic ∧ Q.natDegree ≤ B * m ∧
      ∀ y : AlgebraicClosure X.K, Polynomial.aeval y Q = 0 ↔
        ∃ γ ∈ CongruenceSubgroup.Gamma M₀, y ^ m = algebraMap X.K (AlgebraicClosure X.K) (X.sl (ofSL γ) f) := by
  classical
  haveI : NeZero M := ⟨hM.ne'⟩
  let π : SL(2, ℤ) →* SL(2, ZMod M) := SpecialLinearGroup.map (Int.castRingHom (ZMod M))
  refine ⟨Fintype.card SL(2, ZMod M), fun m hm f hf => ?_⟩
  let g : SL(2, ZMod M) → X.K := fun x => X.sl (ofSL (Function.invFun π x)) f
  let S : Finset X.K := (Finset.univ.image g).filter
    (fun c => ∃ γ ∈ CongruenceSubgroup.Gamma M₀, X.sl (ofSL γ) f = c)
  have hS : ∀ c, c ∈ S ↔ ∃ γ ∈ CongruenceSubgroup.Gamma M₀, X.sl (ofSL γ) f = c := by
    intro c
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨γ, -, rfl⟩ := h
    exact ⟨π γ, sl_eq_of_map_eq X hf (Function.invFun_eq (f := π) ⟨γ, rfl⟩)⟩
  have hcard : S.card ≤ Fintype.card SL(2, ZMod M) :=
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  let p : Polynomial X.K := ∏ c ∈ S, (Polynomial.X ^ m - Polynomial.C c)
  have hpmon : p.Monic := Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_pow_sub_C c hm.ne'
  have hpdeg : p.natDegree = S.card * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun c _ => Polynomial.monic_X_pow_sub_C c hm.ne']
    simp [Polynomial.natDegree_X_pow_sub_C]
  have hpinv : ∀ δ ∈ CongruenceSubgroup.Gamma M₀, p.map (X.sl (ofSL δ) : X.K →+* X.K) = p := by
    intro δ hδ
    simp only [p, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have himg : S.image (X.sl (ofSL δ)) = S := by
      ext y
      simp only [Finset.mem_image, hS]
      constructor
      · rintro ⟨z, ⟨γ, hγ, rfl⟩, rfl⟩
        exact ⟨γ * δ, mul_mem hγ hδ, by rw [map_mul, X.sl_mul]⟩
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨_, ⟨γ * δ⁻¹, mul_mem hγ (inv_mem hδ), rfl⟩, by
          rw [← X.sl_mul, ← map_mul, inv_mul_cancel_right]⟩
    conv_rhs => rw [← himg]
    rw [Finset.prod_image (fun a _ b _ h => (X.sl (ofSL δ)).injective h)]
    rfl
  have hlift : p.map (algebraMap X.K (AlgebraicClosure X.K)) ∈
      Polynomial.lifts (algebraMap (levF X M₀) (AlgebraicClosure X.K)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    refine ⟨⟨_, (mem_levF X M₀ _).2 ⟨p.coeff i, fun δ hδ => ?_, rfl⟩⟩, by rw [Polynomial.coeff_map]; rfl⟩
    conv_rhs => rw [← hpinv δ hδ]
    rw [Polynomial.coeff_map]
    rfl
  obtain ⟨q, hqmap, hqdeg, hqmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hpmon.map _)
  refine ⟨q, hqmon, ?_, fun y => ?_⟩
  · rw [hqdeg, Polynomial.natDegree_map, hpdeg]
    exact Nat.mul_le_mul_right _ hcard
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hqmap]
    simp only [p, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, hS]
    constructor
    · rintro ⟨_, ⟨γ, hγ, rfl⟩, h⟩
      exact ⟨γ, hγ, h⟩
    · rintro ⟨γ, hγ, h⟩
      exact ⟨_, ⟨γ, hγ, rfl⟩, h⟩
end GlobalTheory.KZ.ES.RootGal
