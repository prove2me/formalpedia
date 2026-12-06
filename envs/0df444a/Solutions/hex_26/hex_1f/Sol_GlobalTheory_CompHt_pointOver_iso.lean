-- Prove2me | solution 1 for GlobalTheory.CompHt.pointOver_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:46:58.530755+00:00
-- url     : https://prove2.me/submissions/cf56258d-0d0c-4d4c-bc5f-127f601b8636

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvr
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_56.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomExtOfGrpPullback
import Theorems.hex_7a.hex_88.Thm_GlobalTheory_CompHt_exists_hom_ext_of_grpPullback
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_6a.hex_92.Thm_GlobalTheory_CompHt_PointOver_isGrpPullback
import Theorems.hex_21.hex_87.Thm_GlobalTheory_Diag_isGrpPullback
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_87.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Out_PullGtPf_isMonHom_of_grpPullback
import Theorems.hex_64.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_isGrpPullback
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompHt
namespace GlobalTheory.CompHt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (p : ℕ) [Fact p.Prime] (C : Type) [Field C] (v : Valuation C ℝ≥0) (O : Type) [CommRing O] [Algebra O C] [StarRing (𝓞 E)] (T : CDVR) (x₀ : Sp T.Fr ⟶ Xo.X) (k : T.Fr →+* C) (kO kO' : T.V →+* O) (P P' : Point p v O (𝓞 E)) (ψ : P.A.A.left ⟶ Xo.univ.t.G.left) (ψ' : P'.A.A.left ⟶ Xo.univ.t.G.left), PointOver P x₀ k kO ψ → PointOver P' x₀ k kO' ψ' → ∃ (α : P.A.A ≅ P'.A.A) (gm : P.G ⟶ P'.G), IsMonHom α.hom ∧ IsMonHom gm ∧ α.hom.left ≫ ψ' = ψ ∧ α.hom.left ≫ P'.gen = P.gen ≫ gm.left ∧ (∀ a, P.oA.act a ≫ α.hom = α.hom ≫ P'.oA.act a) ∧ LBIso P.A.L (P'.A.L.pull α.hom.left) := by
  intro E _ _ _ H Dw l Xo p _ C _ v O _ _ _ T x₀ k kO kO' P P' ψ ψ' h h'
  obtain rfl : kO = kO' := RingHom.ext fun a => P.integers.hom_inj ((h.1 a).trans (h'.1 a).symm)
  obtain ⟨α, hα, hαψ⟩ := grpPullback_iso h.isGrpPullback h'.isGrpPullback
  have hact : ∀ a, P.oA.act a ≫ α.hom = α.hom ≫ P'.oA.act a := fun a =>
    Over.OverMorphism.ext (h'.isGrpPullback.1.hom_ext
      (by rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, hαψ, h'.act a, h.act a,
        ← Category.assoc, hαψ])
      ((Over.w _).trans (Over.w _).symm))
  obtain ⟨-, G, t, m₁, m₂, π, φ, hπ, -, hφ, e₂, e₁, hL⟩ := h
  obtain ⟨-, G', t', n₁, n₂, π', φ', hπ', -, hφ', e₂', e₁', hL'⟩ := h'
  obtain ⟨β, hβ, hβφ⟩ := grpPullback_iso m₁.cart n₁.cart
  obtain ⟨f, hf, hfβ⟩ := exists_hom_ext_of_grpPullback G.semi G'.semi m₂.cart n₂.cart β.hom
  have w : (π ≫ f.left) ≫ G'.G.hom = P.G.hom ≫ spMap kO := by rw [Category.assoc, Over.w, hπ.1.w]
  let gm : P.G ⟶ P'.G := Over.homMk (hπ'.1.lift _ _ w) (hπ'.1.lift_snd _ _ w)
  have hgm : gm.left ≫ π' = π ≫ f.left := hπ'.1.lift_fst _ _ w
  have c : α.hom.left ≫ φ' = φ ≫ β.hom.left := n₁.cart.1.hom_ext
    (by rw [Category.assoc, Category.assoc, e₁', hβφ, e₁, hαψ])
    (by rw [Category.assoc, Category.assoc, Over.w, hφ.1.w, hφ'.1.w, Over.w_assoc])
  refine ⟨α, gm, hα, Out.PullGtPf.isMonHom_of_grpPullback hπ hπ' f gm hgm, hαψ, ?_, hact, ?_⟩
  · refine hπ'.1.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hgm, ← e₂', ← Category.assoc, c, ← Category.assoc, ← e₂,
        Category.assoc, Category.assoc, hfβ]
    · rw [Category.assoc, Category.assoc, Over.w, P.gen_pull.1.w, P'.gen_pull.1.w, Over.w_assoc]
  · refine LBIso.trans P.A.isLB (pull_isLB Xo.univ.t.PP.isLB ψ) (pull_isLB P'.A.isLB _) hL (LBIso.symm ?_)
    exact LBIso.chartPull (Geo.Tor.chartPullPull P'.A.L _ _ rfl)
      (chartPullSame Xo.univ.t.PP.L (fun _ : PUnit => ψ) (fun _ => ψ') (fun _ => 1) _ (fun _ => hαψ.symm)) hL'
end GlobalTheory.CompHt
