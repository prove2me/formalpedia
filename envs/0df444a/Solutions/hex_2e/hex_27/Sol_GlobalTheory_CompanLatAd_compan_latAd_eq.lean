-- Prove2me | solution 1 for GlobalTheory.CompanLatAd.compan_latAd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:53:32.821029+00:00
-- url     : https://prove2.me/submissions/97764978-d4ab-4327-9704-ae538f3b0f94

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PulledLatticeVectorMemDualBaseLatticeCompletion
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobal
import Definitions.hex_86.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLatticeBidual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionLatticeAdelicLatticeLocalizationEq
import Theorems.hex_7b.hex_46.Thm_GlobalTheory_CompanLatAd_mem_latS_sup_smul_iff
import Theorems.hex_d3.hex_f9.Thm_GlobalTheory_CompanLatAd_isLattice_compan
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_48.hex_06.Thm_Formalism_UG_P_csGlob_lattice
import Theorems.hex_95.hex_b1.Thm_GlobalTheory_AdelTranslate_span_eq_top
import Theorems.hex_47.hex_ec.Thm_GlobalTheory_DualCompletion_dual_move
import Theorems.hex_0c.hex_ee.Thm_GlobalTheory_DualFamily_span_eq_top
import Theorems.hex_81.hex_f4.Thm_GlobalTheory_LatLocGlob_mem_of_forall_locLat
import Theorems.hex_de.hex_25.Thm_GlobalTheory_LocCarry_mem_latS_latAd_iff
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_1d.hex_86.Thm_GlobalTheory_MemDual_bc_prV_mem_UPts
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_c1.hex_63.Thm_GlobalTheory_OrthoCoord_span_eq_top
import Theorems.hex_ac.hex_e9.Thm_GlobalTheory_PrincipalCompletion_fg
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_e7.hex_b2.Thm_GlobalTheory_ThetaTranslSpan_span_eq_top
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanLatAd
namespace GlobalTheory.CompanLatAd
theorem _root_.solution {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (sp : Spaces R F E) {N : ℕ} (σ : E →ₐ[F] E) (hσ : (σ : E →+* E) = sp.cm.sig) (J : Matrix (Fin N) (Fin N) E)
    (hJ : IsUnit J.det) (a : 𝓞 E) (x : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (hx : x ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F)) (Lb : Submodule (𝓞 E) (Fin N → E)) (hfg : Lb.FG)
    (hspan : Submodule.span E (Lb : Set (Fin N → E)) = ⊤) :
    compan (sp := sp) J a (latAd x Lb) = latAd x (compan (sp := sp) J a Lb) := by
  have hcomp : ∀ M : Submodule (𝓞 E) (Fin N → E),
      compan (sp := sp) J a M = M ⊔ Ideal.span {a} • dualL (σ : E →+* E) J M := by
    intro M
    unfold compan dualL
    rw [hσ]
  have hLb : Submodule.IsLattice E Lb := ⟨hfg, hspan⟩
  have hfin : Module.Finite (𝓞 E) Lb := Module.Finite.iff_fg.mpr hfg
  have hlatAd : ∀ M : Submodule (𝓞 E) (Fin N → E), Submodule.IsLattice E M → Submodule.IsLattice E (latAd x M) := by
    intro M hM
    have e : latAd x M = Formalism.UG.CS.globLat x M := Submodule.span_eq (Formalism.UG.CS.globLat x M)
    rw [e]
    exact Formalism.UG.P.csGlob_lattice M (Module.Finite.iff_fg.mpr hM.fg) hM.span_eq_top x
  have hΛ := hlatAd Lb hLb
  have hcL := isLattice_compan sp J hJ a Lb hLb
  have hcΛ := isLattice_compan sp J hJ a (latAd x Lb) hΛ
  have hRHS := hlatAd _ hcL
  have key : ∀ (v : HeightOneSpectrum (𝓞 F)) (z : Fin N → E ⊗[F] v.adicCompletion F),
      z ∈ latS (F := F) (v.adicCompletion F) (intV E v) (compan (sp := sp) J a (latAd x Lb)) ↔
        z ∈ latS (F := F) (v.adicCompletion F) (intV E v) (latAd x (compan (sp := sp) J a Lb)) := by
    intro v z
    set g := bc (prV (E := E) v) x with hg
    have hgU : g ∈ UPts σ J (v.adicCompletion F) := GlobalTheory.MemDual.bc_prV_mem_UPts σ J v hx
    have hcar1 := GlobalTheory.LocCarry.mem_latS_latAd_iff x Lb hfin hspan v
    have hcar2 := GlobalTheory.LocCarry.mem_latS_latAd_iff x (compan (sp := sp) J a Lb)
      (Module.Finite.iff_fg.mpr hcL.fg) hcL.span_eq_top v
    have hdm := GlobalTheory.DualCompletion.dual_move F E σ N J v (latAd x Lb) Lb g hJ hΛ hLb hgU hcar1
    have hgg : ∀ w : Fin N → E ⊗[F] v.adicCompletion F, ((g⁻¹ : GL (Fin N) _) : Matrix (Fin N) (Fin N) _) *ᵥ
        ((g : Matrix (Fin N) (Fin N) _) *ᵥ w) = w := by
      intro w
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    have hgg' : ∀ w : Fin N → E ⊗[F] v.adicCompletion F, (g : Matrix (Fin N) (Fin N) _) *ᵥ
        (((g⁻¹ : GL (Fin N) _) : Matrix (Fin N) (Fin N) _) *ᵥ w) = w := by
      intro w
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    rw [hcar2, hcomp, hcomp, mem_latS_sup_smul_iff, mem_latS_sup_smul_iff]
    constructor
    · rintro ⟨m, hm, w, hw, rfl⟩
      exact ⟨_, (hcar1 m).1 hm, _, (hdm w).1 hw, by rw [Matrix.mulVec_add, Matrix.mulVec_smul]⟩
    · rintro ⟨m, hm, w, hw, he⟩
      refine ⟨(g : Matrix (Fin N) (Fin N) _) *ᵥ m, (hcar1 _).2 (by rw [hgg]; exact hm),
        (g : Matrix (Fin N) (Fin N) _) *ᵥ w, (hdm _).2 (by rw [hgg]; exact hw), ?_⟩
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← he, hgg']
  apply le_antisymm
  · intro w hw
    refine GlobalTheory.LatLocGlob.mem_of_forall_locLat (F := F) _ (Module.Finite.iff_fg.mpr hRHS.fg) hRHS.span_eq_top w fun v => ?_
    exact (key v _).1 (Submodule.subset_span ⟨w, hw, rfl⟩)
  · intro w hw
    refine GlobalTheory.LatLocGlob.mem_of_forall_locLat (F := F) _ (Module.Finite.iff_fg.mpr hcΛ.fg) hcΛ.span_eq_top w fun v => ?_
    exact (key v _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)
end GlobalTheory.CompanLatAd
