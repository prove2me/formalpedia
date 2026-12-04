-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Lift.uniform_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:09:39.776574+00:00
-- url     : https://prove2.me/submissions/49269bf0-4189-443c-a706-10d6e4ad0d30

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_70.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneousStatement
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealFiltrationSaturated
import Theorems.hex_bd.hex_72.Thm_GlobalTheory_CompanionTheory_GE_Lift_phi_sub
import Theorems.hex_df.hex_f9.Thm_GlobalTheory_CompanionTheory_GE_Lift_phi_X_pow_mul
import Theorems.hex_59.hex_5a.Thm_GlobalTheory_CompanionTheory_GE_Lift_phi_mem_map
import Theorems.hex_74.hex_91.Thm_GlobalTheory_CompanionTheory_GE_Lift_phi_isHomogeneous
import Theorems.hex_b9.hex_86.Thm_GlobalTheory_CompanionTheory_GE_Lift_exists_lift
import Theorems.hex_ca.hex_8a.Thm_GlobalTheory_CompanionTheory_GE_Lift_phi_lift
import Theorems.hex_c2.hex_d3.Thm_GlobalTheory_CompanionTheory_GE_Lift_lift_isHomogeneous
import Theorems.hex_39.hex_44.Thm_GlobalTheory_CompanionTheory_GE_Lift_pow_mul_le
import Theorems.hex_cf.hex_5c.Thm_GlobalTheory_CompanionTheory_GE_Lift_mem_reesIdeal
import Theorems.hex_75.hex_d1.Thm_GlobalTheory_CompanionTheory_GE_Lift_reesIdeal_homog
import Theorems.hex_b2.hex_97.Thm_GlobalTheory_CompanionTheory_GE_Lift_homogIdeal_map
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_62.hex_fd.Thm_GlobalTheory_T_compatible_sections_glue_homogeneous
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Lift
variable {R : Type} [CommRing R] (I : Ideal R) (N : ℕ)
variable {I N}
namespace GlobalTheory.CompanionTheory.GE.Lift
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (N : ℕ)
    (L : ℕ → Ideal (MvPolynomial (Fin (N + 1)) R)),
    (∀ e, HomogIdeal (L e)) →
    (∀ e, (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R) ≤ L e) →
    (∀ e f, (∀ k, ∃ m : ℕ, X k ^ m * f ∈ L e) → f ∈ L e) →
    (∀ e, ∀ f ∈ L e, ∀ k, ∃ m : ℕ, X k ^ m * f ∈
      L (e + 1) ⊔ (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R)) →
    ∃ n₀ : ℕ, ∀ e n, n₀ ≤ n → ∀ f ∈ L e, f.IsHomogeneous n →
      ∃ f' ∈ L (e + 1), f'.IsHomogeneous n ∧
        f - f' ∈ (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R) := by
  intro R _ _ I N L hhom hbase hsat hcompat
  have hL : ∀ k e, (I.map (C : R →+* MvPolynomial (Fin (N + 1)) R)) ^ k * L e ≤ L (e + k) :=
    GlobalTheory.CompanionTheory.GE.Lift.pow_mul_le I L hbase hsat hcompat
  obtain ⟨n₀, hn₀⟩ := GlobalTheory.T.compatible_sections_glue_homogeneous (reesAlgebra I) N
    (GlobalTheory.CompanionTheory.GE.Lift.reesIdeal L hL) (GlobalTheory.CompanionTheory.GE.Lift.reesIdeal_homog hhom hL)
  refine ⟨n₀, fun e n hn f hf hfh => ?_⟩
  choose m hm using hcompat e f hf
  set k := Finset.univ.sup m with hk
  have hv : ∀ i, ∃ v ∈ (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R),
      v.IsHomogeneous (n + k) ∧ X i ^ k * f - v ∈ L (e + 1) := by
    intro i
    obtain ⟨c, hc⟩ : ∃ c, k = m i + c :=
      Nat.exists_eq_add_of_le (Finset.le_sup (f := m) (Finset.mem_univ i))
    have hmem : X i ^ k * f ∈
        L (e + 1) ⊔ (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R) := by
      have h := Ideal.mul_mem_left _ (X i ^ c) (hm i)
      convert h using 1
      rw [hc, pow_add]
      ring
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 hmem
    have hXf : (X i ^ k * f).IsHomogeneous (n + k) := by
      rw [add_comm n k]
      exact (MvPolynomial.isHomogeneous_X_pow i k).mul hfh
    refine ⟨homogeneousComponent (n + k) w,
      GlobalTheory.CompanionTheory.GE.Lift.homogIdeal_map (I ^ (e + 1)) (n + k) w hw,
      MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
    have hfix : homogeneousComponent (n + k) (X i ^ k * f) = X i ^ k * f := by
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).2 hXf), if_pos rfl]
    rw [← hfix, ← map_sub, ← huw, add_sub_cancel_right]
    exact hhom (e + 1) (n + k) u hu
  choose v hvI hvh hvL using hv
  choose τ hτ using fun i => GlobalTheory.CompanionTheory.GE.Lift.exists_lift (e + 1) (v i) (hvI i)
  obtain ⟨g, hg, hgm⟩ := hn₀ n hn k τ
    (fun i => GlobalTheory.CompanionTheory.GE.Lift.lift_isHomogeneous (hτ i) (hvh i)) (by
      intro i j
      refine ⟨0, ?_⟩
      rw [pow_zero, one_mul, GlobalTheory.CompanionTheory.GE.Lift.mem_reesIdeal]
      intro d
      rw [GlobalTheory.CompanionTheory.GE.Lift.phi_sub, GlobalTheory.CompanionTheory.GE.Lift.phi_X_pow_mul, GlobalTheory.CompanionTheory.GE.Lift.phi_X_pow_mul,
        GlobalTheory.CompanionTheory.GE.Lift.phi_lift (hτ i), GlobalTheory.CompanionTheory.GE.Lift.phi_lift (hτ j)]
      split_ifs with hd
      · subst hd
        have h := sub_mem (Ideal.mul_mem_left _ (X i ^ k) (hvL j))
          (Ideal.mul_mem_left _ (X j ^ k) (hvL i))
        convert h using 1
        ring
      · simp)
  refine ⟨f - GlobalTheory.CompanionTheory.GE.Lift.phi I N (e + 1) g, ?_,
    hfh.sub (GlobalTheory.CompanionTheory.GE.Lift.phi_isHomogeneous (e + 1) n hg), ?_⟩
  · apply hsat (e + 1)
    intro i
    obtain ⟨p, hp⟩ := hgm i
    refine ⟨p + k, ?_⟩
    have h1 := GlobalTheory.CompanionTheory.GE.Lift.mem_reesIdeal.1 hp (e + 1)
    rw [GlobalTheory.CompanionTheory.GE.Lift.phi_X_pow_mul, GlobalTheory.CompanionTheory.GE.Lift.phi_sub, GlobalTheory.CompanionTheory.GE.Lift.phi_X_pow_mul,
      GlobalTheory.CompanionTheory.GE.Lift.phi_lift (hτ i), if_pos rfl] at h1
    have h := sub_mem (Ideal.mul_mem_left _ (X i ^ p) (hvL i)) h1
    convert h using 1
    ring
  · rw [sub_sub_cancel]
    exact GlobalTheory.CompanionTheory.GE.Lift.phi_mem_map (e + 1) g
end GlobalTheory.CompanionTheory.GE.Lift
