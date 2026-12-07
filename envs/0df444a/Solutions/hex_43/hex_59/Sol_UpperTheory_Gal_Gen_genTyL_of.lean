-- Prove2me | solution 1 for UpperTheory.Gal.Gen.genTyL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:54:17.276391+00:00
-- url     : https://prove2.me/submissions/d8856d62-21b3-48e8-9b69-493b210226d8

import Definitions.hex_d6.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_BlockBoundAlt
import Definitions.hex_ef.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAlgebraicFormWeightLevelSmoothAtPlaceStatement
import Definitions.hex_a5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_OpOfSmul
import Theorems.hex_af.hex_93.Thm_UpperTheory_Gal_Gen_part_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_58.hex_fd.Thm_GlobalTheory_Cong_LinApprox_mono
import Theorems.hex_64.hex_65.Thm_GlobalTheory_Cong_PolyApprox_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_27.hex_75.Thm_UpperTheory_Gal_Gen_intW_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Gen
open GlobalTheory.CongW (IntMat wtSize HasTypeVec IsIntegralOpW)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
namespace UpperTheory.Gal.Gen
theorem _root_.solution (hW : GenW) (hH : HypOf) (hSm : SmoothAt) (hL : LevFacts) (hTy : TyStep) : GlobalTheory.CongW.GenTyL := by
  intro E _ _ _ l _ ι a ha w₀ hl hs K hK lam Jx t η ht hact Fam hFam hcof S hS D _ hD0 U hU
  have hd : GenData w₀ K S fun _ => MvPolynomial.map (Int.castRingHom ℂ) D :=
    ⟨fun w hw => (hS w hw).1, fun w hw => (hS w hw).2.1, fun w hw => hH E a K hK.compact w (hS w hw).1 (hS w hw).2.2,
      fun _ _ h => hD0 (MvPolynomial.map_injective _ Int.cast_injective (h.trans (map_zero _).symm))⟩
  have hl1 : ‖((l : ℕ) : Qbar l)‖ < 1 := by
    have h := PadicAlgCl.norm_extends l (l : ℚ_[l])
    rw [map_natCast] at h
    rw [h, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
  refine (hW E l ι a ha w₀ hl hs K hK lam S _ hd (fun U' => ∃ (J : Subgroup (GL (Fin a) (w₀.adicCompletion E))) (m : ℕ)
    (θ : J →* Multiplicative (ZMod (l ^ m))), Fam J m θ ∧ ∃ χ : Multiplicative (ZMod (l ^ m)) →* ℂˣ, χ ≠ 1 ∧
      HasTypeVec w₀ K J θ χ U') ?_ Jx t η (fun j => intW_of (ht j)) hact U hU).mono ?_
  · intro f hf ε hε
    obtain ⟨N, hN, hfN⟩ := hSm E a w₀ hs _ f
    obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hε hl1
    obtain ⟨J, m, θ, hm, hJN, hF⟩ := hcof (interior N) isOpen_interior (mem_interior_iff_mem_nhds.2 hN) m₀
    obtain ⟨hJo, hJc, hJt, -⟩ := hFam J m θ hF
    have hfJ : f ∈ fixedBy (Wt.ofFam lam) (lev K w₀ J) := by
      intro c hc v g
      obtain ⟨k, hk, x, hx, hxJ, rfl⟩ := ((hL E a w₀ hs K hK J hJo hJc).2.1 c).1 hc
      rw [← mul_assoc, hfN x hx (interior_subset (hJN hxJ)), hf k hk]
    obtain ⟨G, hG, e, he, hGe⟩ := hTy E l ι a w₀ hs K hK _ J hJo hJc hJt m θ f hfJ
    exact ⟨G, part_mono _ _ (fun U h => ⟨J, m, θ, hF, h⟩) hG, e, fun g => (he g).trans
      ((pow_le_pow_of_le_one (norm_nonneg _) hl1.le hm).trans hm₀.le), hGe⟩
  · rintro _ ⟨U', h1, h2, h3, rfl⟩
    refine ⟨U', h1, h2, fun w hw σ hσ B hB α hα => ?_, rfl⟩
    have := h3 w hw α ⟨σ, hσ, hα ▸ hB⟩
    rw [MvPolynomial.eval_map] at this
    rw [MvPolynomial.aeval_def]
    exact this
end UpperTheory.Gal.Gen
