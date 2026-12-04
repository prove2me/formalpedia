-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Family.exists_X_pow_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:09:30.943962+00:00
-- url     : https://prove2.me/submissions/ecc04878-6b12-49b3-bdbe-fbcc55291ccd

import Mathlib
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_dd.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsForm
import Definitions.hex_7a.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPow
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_25.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousForm
import Definitions.hex_1b.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningVanishingIdealSystem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_11.hex_e3.Thm_GlobalTheory_CompanionTheory_GE_MemVan_KilledIn_add
import Theorems.hex_c3.hex_be.Thm_GlobalTheory_CompanionTheory_GE_MemVan_KilledIn_mul
import Theorems.hex_ec.hex_4d.Thm_GlobalTheory_CompanionTheory_GE_exists_killsForm_X_pow_mul
import Theorems.hex_d7.hex_eb.Thm_GlobalTheory_CompanionTheory_GE_mem_vanIdeal_iff_killsForm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_6c.hex_08.Thm_GlobalTheory_ProjSpace_Model_exists_formOn
import Theorems.hex_82.hex_23.Thm_GlobalTheory_ProjSpace_formOn_chart_inj
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_11.hex_38.Thm_P2M_GlobalTheory_CompanionTheory_GE_ker_thick__chart_796f573e0da6
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
open GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Family
variable {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.CompanionTheory.GE.Family
theorem _root_.solution {Y Z : Scheme.{0}} (φ : Y ⟶ PSpace R N) [QuasiCompact φ]
    (ψ : Z ⟶ PSpace R N) [QuasiCompact ψ] (I : Ideal R) (e : ℕ)
    (hker : Scheme.Hom.ker ψ = Scheme.Hom.ker φ ⊔ Scheme.Hom.ker (thickι R I N e))
    {n : ℕ} {f : MvPolynomial (Fin (N + 1)) R} {hf : f.IsHomogeneous n}
    (hK : KillsForm ψ n f hf) (k : Fin (N + 1)) :
    ∃ m : ℕ, X k ^ m * f ∈ vanIdeal φ ⊔
      (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R) := by
  have h1 : formOn (chart R N k) k le_rfl n f hf ∈
      (Scheme.Hom.ker ψ).ideal ⟨chart R N k, isAffineOpen_chart R N k⟩ := by
    rw [Scheme.Hom.ker_apply]
    exact hK k
  rw [hker, Scheme.IdealSheafData.ideal_sup] at h1
  obtain ⟨s, hs, s', hs', hss⟩ := Submodule.mem_sup.1 h1
  obtain ⟨c, t, ht, htm, rfl⟩ := (GlobalTheory.CompanionTheory.GE.ker_thickι_chart I N e k).1 s' hs'
  obtain ⟨a, b, hb, rfl⟩ := GlobalTheory.ProjSpace.Model.exists_formOn k s
  rw [Scheme.Hom.ker_apply] at hs
  obtain ⟨m, hm, hkill⟩ := GlobalTheory.CompanionTheory.GE.exists_killsForm_X_pow_mul φ a b hb k hs
  have hmem : X k ^ m * b ∈ vanIdeal φ := (GlobalTheory.CompanionTheory.GE.mem_vanIdeal_iff_killsForm φ _ _ hm).2 hkill
  have key : X k ^ (a + c) * f = X k ^ (n + c) * b + X k ^ (n + a) * t := by
    have hL : (X k ^ (a + c) * f : MvPolynomial (Fin (N + 1)) R).IsHomogeneous (a + c + n) :=
      (isHomogeneous_X_pow k _).mul hf
    have hR : (X k ^ (n + c) * b + X k ^ (n + a) * t :
        MvPolynomial (Fin (N + 1)) R).IsHomogeneous (a + c + n) := by
      refine IsHomogeneous.add ?_ ?_
      · have := (isHomogeneous_X_pow (R := R) k (n + c)).mul hb
        rwa [show n + c + a = a + c + n by ring] at this
      · have := (isHomogeneous_X_pow (R := R) k (n + a)).mul ht
        rwa [show n + a + c = a + c + n by ring] at this
    refine (formOn_chart_inj R N k hL hR).1 ?_
    simp only [formOn_eq_aeval, map_add, map_mul, map_pow, aeval_X, ratioOn_self, one_pow,
      one_mul] at hss ⊢
    exact hss.symm
  refine ⟨m + a + c, ?_⟩
  have e1 : X k ^ (m + a + c) * f =
      X k ^ (n + c) * (X k ^ m * b) + X k ^ (m + n + a) * t := by
    have : X k ^ (m + a + c) * f = X k ^ m * (X k ^ (a + c) * f) := by ring
    rw [this, key]; ring
  rw [e1]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_sup_left hmem))
    (Ideal.mul_mem_left _ _ (Ideal.mem_sup_right htm))
end GlobalTheory.CompanionTheory.GE.Family
