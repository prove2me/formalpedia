-- Prove2me | solution 1 for GlobalTheory.JacGeom.isJacMap_of_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:42:05.625894+00:00
-- url     : https://prove2.me/submissions/84b4a4fd-0ad6-4b69-8209-4c0446e4c11d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_8f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsJacMapZero
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_09.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryMatrixSurjective
import Definitions.hex_05.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConduct
import Definitions.hex_5d.hex_cf.Def_Development_AutomorphicArithmetic_LocalEmbeddings_OppLagr
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Theorems.hex_c9.hex_0e.Thm_GlobalTheory_JacGeom_char_idl
import Theorems.hex_fc.hex_28.Thm_GlobalTheory_JacGeom_exists_adapted
import Theorems.hex_d4.hex_6f.Thm_GlobalTheory_JacGeom_one_mem_UAt
import Theorems.hex_3e.hex_76.Thm_GlobalTheory_JacGeom_isPair_triple
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2b.hex_aa.Thm_GlobalTheory_ChrWLocal_chrW_local
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_d6.hex_2d.Thm_GlobalTheory_FinWeilO_coe_smul
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_92.hex_d0.Thm_GlobalTheory_T_theta_action_exists
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_89.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eB
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.JacGeom
namespace GlobalTheory.JacGeom
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b)
    (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a (b + 2)) (Rf : FinMaps F a (b + 2))
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F a b) (Rf₁ : FinMaps F a b),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∀ (v : Pl F) (t : E →ₐ[F] Fv F v), ∃ (c : GL (Fin (a + (b + 2))) (Fv F v)) (c₁ : GL (Fin (a + b)) (Fv F v)),
        GlobalTheory.KSplit.IsSmU (chrW X.α t) ∧ GlobalTheory.KSplit.IsSmU (chrW X.β t) ∧
        ∀ (eB : Rf.Pi v ≃ₗ[ℂ] GlobalTheory.KSplit.indSp a (b + 2) (chrW X.α t) (chrW X.β t))
          (eS : Rf₁.Pi v ≃ₗ[ℂ] GlobalTheory.KSplit.indSp a b (chrW X.α t) (chrW X.β t)),
          (∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB (Fin a × Fin (a + (b + 2)) → Fv F v),
            ∀ φ₁ ∈ SB (Fin a × Fin (a + (b + 2)) → Fv F v), Acts (evFin F v) (om (1, h)) φ φ₁ →
            ∀ g : GL (Fin (a + (b + 2))) (Fv F v), (eB (Rf.p v φ₁) : GL (Fin (a + (b + 2))) (Fv F v) → ℂ) g =
              (eB (Rf.p v φ) : GL (Fin (a + (b + 2))) (Fv F v) → ℂ) (g * GlobalTheory.KSplit.locMat t c h)) →
          (∀ h ∈ UAt σ G₁.W (evFin F v), ∀ φ ∈ SB (Fin a × Fin (a + b) → Fv F v),
            ∀ φ₁ ∈ SB (Fin a × Fin (a + b) → Fv F v), Acts (evFin F v) (om₁ (1, h)) φ φ₁ →
            ∀ g : GL (Fin (a + b)) (Fv F v), (eS (Rf₁.p v φ₁) : GL (Fin (a + b)) (Fv F v) → ℂ) g =
              (eS (Rf₁.p v φ) : GL (Fin (a + b)) (Fv F v) → ℂ) (g * GlobalTheory.KSplit.locMat t c₁ h)) →
          ∀ φ : Rf.Pi v →ₗ[ℂ] Rf₁.Pi v,
            (∀ u ∈ unip σ G.W H', u ∈ UAt σ G.W (evFin F v) → ∀ ψ ∈ SB (Fin a × Fin (a + (b + 2)) → Fv F v),
              ∀ ψ₁ ∈ SB (Fin a × Fin (a + (b + 2)) → Fv F v), Acts (evFin F v) (om (1, u)) ψ ψ₁ →
                φ (Rf.p v ψ₁) = φ (Rf.p v ψ)) →
            (∀ (s : (AE F E)ˣ) (h₁ : UA σ G₁.W.J) (m : UA σ G.W.J), IsLevi H' s h₁ m → m ∈ UAt σ G.W (evFin F v) →
              h₁ ∈ UAt σ G₁.W (evFin F v) → ∀ ψ ∈ SB (Fin a × Fin (a + (b + 2)) → Fv F v),
              ∀ ψ₁ ∈ SB (Fin a × Fin (a + (b + 2)) → Fv F v), Acts (evFin F v) (om (1, m)) ψ ψ₁ →
              ∀ θ ∈ SB (Fin a × Fin (a + b) → Fv F v), ∀ θ₁ ∈ SB (Fin a × Fin (a + b) → Fv F v),
              Acts (evFin F v) (om₁ (1, h₁)) θ θ₁ → φ (Rf.p v ψ) = Rf₁.p v θ →
                φ (Rf.p v ψ₁) = ((X.β s : ℂ) * (((absE F E s : ℝ) ^ ((a : ℝ) / 2) : ℝ) : ℂ)) • Rf₁.p v θ₁) →
            GlobalTheory.JacLine.IsJacMap a b (chrW X.α t) (chrW X.β t)
              (fun x => (chrW X.β t x : ℂ) * GlobalTheory.SplitFlip.apow x ((a : ℂ) / 2))
              (fun y => (chrW X.β t y : ℂ) * GlobalTheory.SplitFlip.apow y (-(a : ℂ) / 2))
              (eS.toLinearMap ∘ₗ φ ∘ₗ eB.symm.toLinearMap) := by
  intro hK F E _ _ _ _ _ σ B a b G G₁ H H' hC X om om' R Rf om₁ om₁' R₁ Rf₁ hM hM₁ v t
  have hB := hM.triple.base
  obtain ⟨c, hc1, hc2⟩ := exists_adapted hB hM.triple.geo.hW hM₁.triple.geo.hW hC.hH' (GlobalTheory.JacLine.blk3 a b) t
  refine ⟨c, 1, (GlobalTheory.ChrWLocal.chrW_local F E _ hM.triple.chars.heckeα v t).1,
    (GlobalTheory.ChrWLocal.chrW_local F E _ hM.triple.chars.heckeβ v t).1, fun eB eS heB heS φ hu hl => ?_⟩
  have hx := (GlobalTheory.T.theta_action_exists hK.base F E σ B _ _ _ _ _ _ _ om _ _ _ _ (isPair_triple hM.triple) v).1 1 (one_mem_UAt _)
  have hx₁ := (GlobalTheory.T.theta_action_exists hK.base F E σ B _ _ _ _ _ _ _ om₁ _ _ _ _ (isPair_triple hM₁.triple) v).1 1 (one_mem_UAt _)
  have tr : ∀ h ∈ UAt σ G.W (evFin F v), ∀ f f₁ : GlobalTheory.KSplit.indSp a (b + 2) (chrW X.α t) (chrW X.β t),
      (∀ g, (f₁ : GL (Fin (a + (b + 2))) (Fv F v) → ℂ) g =
        (f : GL (Fin (a + (b + 2))) (Fv F v) → ℂ) (g * GlobalTheory.KSplit.locMat t c h)) →
      ∃ ψ ∈ SB (Fin a × Fin (a + (b + 2)) → Fv F v), ∃ ψ₁ ∈ SB (Fin a × Fin (a + (b + 2)) → Fv F v),
        Acts (evFin F v) (om (1, h)) ψ ψ₁ ∧ eB.symm f = Rf.p v ψ ∧ eB.symm f₁ = Rf.p v ψ₁ := by
    intro h hh f f₁ hf
    obtain ⟨ψ, hψ, e⟩ : eB.symm f ∈ (SB _).map (Rf.p v) := (hM.fin.onto v).symm ▸ Submodule.mem_top
    obtain ⟨ψ₁, ⟨hψ₁, H₁⟩, -⟩ := hx h hh ψ hψ
    refine ⟨ψ, hψ, ψ₁, hψ₁, H₁, e.symm, ?_⟩
    rw [LinearEquiv.symm_apply_eq]
    refine Subtype.ext (funext fun g => ?_)
    rw [heB h hh ψ hψ ψ₁ hψ₁ H₁, e, LinearEquiv.apply_symm_apply, hf]
  refine ⟨fun u Xm Ym hU f f₁ hf => ?_, fun m x y g hm f f₁ hf k => ?_⟩
  · obtain ⟨h, hh, rfl, hn⟩ := hc1 u Xm Ym hU
    obtain ⟨ψ, hψ, ψ₁, hψ₁, H₁, e, e₁⟩ := tr h hh f f₁ hf
    show eS (φ (eB.symm f₁)) = eS (φ (eB.symm f))
    rw [e, e₁, hu h hn hh ψ hψ ψ₁ hψ₁ H₁]
  · obtain ⟨h, hh, rfl, h₁, hh₁, rfl, hL⟩ := hc2 m x y g hm
    obtain ⟨ψ, hψ, ψ₁, hψ₁, H₁, e, e₁⟩ := tr h hh f f₁ hf
    obtain ⟨θ, hθ, eθ⟩ : φ (Rf.p v ψ) ∈ (SB _).map (Rf₁.p v) := (hM₁.fin.onto v).symm ▸ Submodule.mem_top
    obtain ⟨θ₁, ⟨hθ₁, H₂⟩, -⟩ := hx₁ h₁ hh₁ θ hθ
    show (eS (φ (eB.symm f₁)) : GL (Fin (a + b)) (Fv F v) → ℂ) k =
      _ * (eS (φ (eB.symm f)) : GL (Fin (a + b)) (Fv F v) → ℂ) _
    rw [e, e₁, hl _ h₁ h hL hh hh₁ ψ hψ ψ₁ hψ₁ H₁ θ hθ θ₁ hθ₁ H₂ eθ.symm, ← eθ, map_smul, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul, heS h₁ hh₁ θ hθ θ₁ hθ₁ H₂, char_idl hB.cm X.β hM.triple.chars.resβ]
end GlobalTheory.JacGeom
