-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl.exists_colFlags
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:23:47.654489+00:00
-- url     : https://prove2.me/submissions/19c29852-e5d0-4db2-8c6b-af9b3c7ea85b

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_a3.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagFramesGenericModelLeftStatement
import Definitions.hex_db.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TensorEquivOfBasisExtensionStatement
import Definitions.hex_ea.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBundleUnderEquivStatement
import Definitions.hex_7e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GMatIsGenericFlag
import Definitions.hex_d1.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LatticePullSplitInjectionStatement
import Definitions.hex_f6.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptLatticeBaseChangeStatement
import Definitions.hex_d3.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_InChartIffOfDominatesStatement
import Definitions.hex_4f.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoordinateTieTransferStatement
import Definitions.hex_1e.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptMorphismCompatStatement
import Definitions.hex_aa.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptDescentGenericPointStatement
import Definitions.hex_2d.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsGenFamRevInvSubfamilyStatement
import Definitions.hex_f9.hex_96.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsGenericTriangularFactorizationStatement
import Definitions.hex_09.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsGenFamAlgebraicIndependentFinrankStatement
import Definitions.hex_18.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameDivisorFormula
import Theorems.hex_38.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_GenFl_exists_mat
import Theorems.hex_9c.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_GenFl_spMap_dual_comp
import Theorems.hex_19.hex_9f.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_FMX_GenFl_gen_of_mat__09f572940cac
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_87.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_genU_above
import Theorems.hex_5d.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_genU_diag
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_9f.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_dual_comp
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_79.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_GenFl_genU_isGenFam
import Theorems.hex_e7.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_GenMat_gMat_om
import Theorems.hex_82.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_GenMat_gMat_w
import Theorems.hex_c5.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_PB_HodgeOver_map_Vgen
import Theorems.hex_8e.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_PB_HodgeOver_map_act
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_67.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_PB_nonempty_basis_Vgen
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_d4.hex_19.Thm_GlobalTheory_T_flag_bundle_under_equiv
import Theorems.hex_3c.hex_29.Thm_GlobalTheory_T_flag_frames_generic_model_left
import Theorems.hex_5e.hex_60.Thm_GlobalTheory_T_hodgeCpt_descent_generic_point
import Theorems.hex_a7.hex_a1.Thm_GlobalTheory_T_hodgeCpt_dual_frame_generic
import Theorems.hex_5d.hex_8b.Thm_GlobalTheory_T_hodgeCpt_lattice_base_change
import Theorems.hex_50.hex_ee.Thm_GlobalTheory_T_hodgeCpt_morphism_compat
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_T_isGenFam_revInv_subfamily
import Theorems.hex_c6.hex_7c.Thm_GlobalTheory_T_lattice_pull_split_injection
import Theorems.hex_5b.hex_29.Thm_GlobalTheory_T_tensor_equiv_of_basis_extension
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_d2.hex_a4.Thm_P2M_GlobalTheory_T_inChart_iff_of_dominates__62038c2c82e4
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K₀ : Type) [Fintype K₀] (J₀ : K₀ → Type) [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (𝔐 : HodgeCpt Y S x₀) (bW : WBases 𝔐) (bO : OmBases 𝔐) (n m : CMType H ⊕ CMType H → ℕ) (φ : ∀ s, Fin (n s) → Module.Dual Ω (EE 𝔐)) (d : ℕ), FormsOK 𝔐 bW bO m φ → 𝔐.IsCover d → ∀ (𝔐' : HodgeCpt Y S (yv (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀)) (pr : 𝔐'.X ⟶ 𝔐.X) (j : 𝔐.Li →+ 𝔐'.Li), HodgeOver 𝔐' 𝔐 pr (algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q))) j → Submodule.span (GenField Ω (rk (CMType H) D.p D.q)) (Set.range j) = ⊤ → (∀ s, 𝔐'.V s = (𝔐.V s).pull 𝔐'.ξ pr j) → ∃ Fl : 𝔐'.Flag, Fl.deg = d ∧ ColFlags 𝔐 bW bO j Fl := by
  classical
  intro E _ _ _ H D l Xo c Y S Ω _ _ K₀ _ J₀ _ x₀ 𝔐 bW bO n m φ d hF hC 𝔐' pr j hO hspan hV
  obtain ⟨hvb, hcc, htw, -⟩ := hF
  obtain ⟨hdom, hff, hcst, hext, hpt⟩ := id hO
  have htie₀ : CoordTie ℤ 𝔐'.ξ (seg (yv (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀)) := by
    convert 𝔐'.tie using 1
    exact Subsingleton.elim _ _
  have htie := GlobalTheory.T.hodgeCpt_dual_frame_generic E H D l Xo c Y S Ω K₀ J₀ x₀ 𝔐 bW bO n φ 𝔐'.X 𝔐'.ξ htie₀
  have hch := GlobalTheory.T.inChart_iff_of_dominates' 𝔐.X 𝔐'.X Ω (GenField Ω (rk (CMType H) D.p D.q)) 𝔐.ξ 𝔐'.ξ pr
    (algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q))) ((k : K₀) → J₀ k) (seg x₀) 𝔐.tie htie₀.gen hdom
  have hfl := GlobalTheory.T.flag_frames_generic_model_left 𝔐.X Ω 𝔐.ξ (EE 𝔐) ((k : K₀) → J₀ k) (seg x₀) (CMType H ⊕ CMType H)
    (rk (CMType H) D.p D.q) (VV 𝔐) (LL 𝔐) m n φ (cc 𝔐 bW bO) 𝔐'.X 𝔐'.ξ pr 𝔐.tie 𝔐.all hvb htw hcc htie 𝔐'.all hdom hch
  obtain ⟨Φ, hΦ⟩ := GlobalTheory.T.tensor_equiv_of_basis_extension Ω (GenField Ω (rk (CMType H) D.p D.q)) 𝔐.Li 𝔐'.Li j hext.1 hext.2 hspan
  have hjΦ : Φ.toLinearMap.toAddMonoidHom.comp
      (TensorProduct.mk Ω (GenField Ω (rk (CMType H) D.p D.q)) 𝔐.Li 1).toAddMonoidHom = j := AddMonoidHom.ext hΦ

  have hW : ∀ τ, (𝔐'.V (.inl τ)).IsFlagVBOn Set.univ (fun k : Fin D.p =>
      ∑ a, genU Ω (rk (CMType H) D.p D.q) (.inl τ) a k • j (bW τ a)) := by
    intro τ
    have h1 := GlobalTheory.T.lattice_pull_split_injection 𝔐.X 𝔐'.X Ω (GenField Ω (rk (CMType H) D.p D.q)) 𝔐.ξ 𝔐'.ξ pr 𝔐.Li (EE 𝔐) (inW 𝔐)
      (LinearMap.fst Ω _ _) (𝔐.V (.inl τ)) D.p (fun a => (bW τ a : 𝔐.Li))
      (genU Ω (rk (CMType H) D.p D.q) (.inl τ)) (LinearMap.ext fun _ => rfl) (hfl (.inl τ))
    have h2 := GlobalTheory.T.flag_bundle_under_equiv 𝔐.X 𝔐'.X Ω (GenField Ω (rk (CMType H) D.p D.q)) 𝔐.ξ 𝔐'.ξ pr 𝔐.Li _ 𝔐'.Li
      (𝔐.V (.inl τ)) _ Φ Set.univ _ _ h1
    rw [hjΦ, ← hV] at h2
    have e : (fun k : Fin D.p => ∑ a, genU Ω (rk (CMType H) D.p D.q) (.inl τ) a k • j (bW τ a)) =
        fun k => Φ (∑ l, genU Ω (rk (CMType H) D.p D.q) (.inl τ) l k •
          TensorProduct.mk Ω (GenField Ω (rk (CMType H) D.p D.q)) 𝔐.Li 1 (bW τ l)) := by
      funext k
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, hΦ]
    rw [e]
    exact h2

  have hv : ∀ τ, ∃ v : Fin D.q → 𝔐.Vgen (.inr τ), ∀ a b, bO τ a (v b) = if a = b then 1 else 0 := by
    intro τ
    obtain ⟨B⟩ := nonempty_basis_Vgen 𝔐 (.inr τ)
    have := Module.Finite.of_basis B
    refine ⟨fun b => (Module.evalEquiv Ω _).symm ((bO τ).coord b), fun a b => ?_⟩
    rw [Module.apply_evalEquiv_symm_apply, Module.Basis.coord_apply, (bO τ).repr_self, Finsupp.single_apply]
  choose v hv using hv
  have hvu : ∀ τ (v' : Fin D.q → 𝔐.Vgen (.inr τ)), (∀ a b, bO τ a (v' b) = if a = b then 1 else 0) → v' = v τ := by
    intro τ v' h'
    obtain ⟨B⟩ := nonempty_basis_Vgen 𝔐 (.inr τ)
    have := Module.Finite.of_basis B
    funext b
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff Ω]
    intro f
    have hf : f ∈ Submodule.span Ω (Set.range (bO τ)) := by rw [(bO τ).span_eq]; trivial
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨a, rfl⟩ := hf; simp [h', hv]
    | zero => simp
    | add f g _ _ h1 h2 => simp only [LinearMap.add_apply, h1, h2, add_zero]
    | smul t f _ h1 => simp only [LinearMap.smul_apply, h1, smul_zero]

  have hO' : ∀ τ, (𝔐'.V (.inr τ)).IsFlagVBOn Set.univ (fun k : Fin D.q =>
      colFrame (fun a => j (v τ a)) (genU Ω (rk (CMType H) D.p D.q) (.inr τ) : Matrix (Fin D.q) (Fin D.q) _)ᵀ⁻¹ k.rev) := by
    intro τ
    have h1 := GlobalTheory.T.lattice_pull_split_injection 𝔐.X 𝔐'.X Ω (GenField Ω (rk (CMType H) D.p D.q)) 𝔐.ξ 𝔐'.ξ pr _ (EE 𝔐) (inO 𝔐 τ)
      ((LinearMap.proj τ).comp (LinearMap.snd Ω _ _)) (omBundle 𝔐 τ) D.q (fun a => bO τ a)
      (genU Ω (rk (CMType H) D.p D.q) (.inr τ)) (LinearMap.ext fun _ => by simp [inO]) (hfl (.inr τ))
    rw [hV]
    exact GlobalTheory.T.hodgeCpt_lattice_base_change E H D l Xo c Y S Ω K₀ J₀ x₀ 𝔐 τ 𝔐'.X _ 𝔐'.ξ pr 𝔐'.Li j (bO τ) (v τ) _ hext hdom (hv τ)
      (fun a => genU_diag (r := rk (CMType H) D.p D.q) (.inr τ) a) (fun a b h => genU_above (r := rk (CMType H) D.p D.q) (.inr τ) a b h) h1

  obtain ⟨ι, hι, hdomι, hfin⟩ := GlobalTheory.T.hodgeCpt_morphism_compat E H D l Xo c Y S Ω _ K₀ _ J₀ _ x₀ _ 𝔐 𝔐' pr _ j d hO hC
  obtain ⟨Li₀, _, _, M₀, j₁, V₀, c₀, hpt₁, hext₁, hV₀, hc₀⟩ :=
    GlobalTheory.T.hodgeCpt_descent_generic_point E H D l Xo c Y S Ω K₀ J₀ x₀ 𝔐 𝔐'.Ω₀ 𝔐'.ξ₀ ι 𝔐'.gen₀ hdomι
  have hjinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun e he => ?_
    by_contra hne
    have h1 := hext.2 1 (fun _ => e) (LinearIndependent.of_subsingleton (0 : Fin 1) hne)
    exact h1.ne_zero (0 : Fin 1) he
  have hrefl : ∀ s w, w ∈ 𝔐.Vgen s ↔ j w ∈ 𝔐'.Vgen s := by
    intro s w
    refine ⟨hO.map_Vgen s, fun h => (Submodule.mem_iInf _).2 fun t => ?_⟩
    have h1 : 𝔐'.ρ t (j w) - 𝔐'.emb s t • j w = 0 := (Submodule.mem_iInf _).1 h t
    show 𝔐.ρ t w - 𝔐.emb s t • w = 0
    have e : 𝔐'.emb s t = algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q)) (𝔐.emb s t) := by
      show 𝔐'.cst _ = _
      rw [hcst]; rfl
    apply hjinj
    rw [map_sub, map_zero, hO.map_act, hext.1, ← e]
    exact h1

  let eb : ∀ s, Fin (labelRk D s) → 𝔐.Li := fun s => match s with
    | .inl τ => fun a => (bW τ a : 𝔐.Li)
    | .inr τ => fun a => (v τ a.rev : 𝔐.Li)
  have heb : ∀ s, LinearIndependent Ω (eb s) ∧ ∀ k, eb s k ∈ 𝔐.Vgen s := by
    rintro (τ | τ)
    · exact ⟨(bW τ).linearIndependent.map' (𝔐.Vgen (.inl τ)).subtype (Submodule.ker_subtype _), fun k => (bW τ k).2⟩
    · have h1 : LinearIndependent Ω (v τ) := LinearIndependent.of_pairwise_dual_eq_zero_one (v τ) (bO τ)
        (fun a b hab => (hv τ a b).trans (if_neg hab)) (fun a => by rw [hv, if_pos rfl])
      have h2 := h1.map' (𝔐.Vgen (.inr τ)).subtype (Submodule.ker_subtype _)
      exact ⟨h2.comp Fin.rev Fin.rev_injective, fun k => (v τ k.rev).2⟩
  have hA : ∀ s, ∃ A : Matrix (Fin (labelRk D s)) (Fin (labelRk D s)) Ω, IsUnit A.det ∧
      ∀ k, eb s k = ∑ l, A l k • j₁ (c₀ s l) := by
    intro s
    obtain ⟨B⟩ := nonempty_basis_Vgen 𝔐 s
    exact exists_mat (𝔐.Vgen s) _ _ (hext₁.2 _ _ (hc₀ s).1) (heb s).1
      (fun k => (hV₀ s _).1 (by rw [← (hc₀ s).2]; exact Submodule.subset_span ⟨k, rfl⟩)) (heb s).2
      (by simpa using Module.finrank_eq_card_basis B) (Module.Finite.of_basis B)
  choose A hAu hAe using hA
  let U : ∀ s, Matrix (Fin (rk (CMType H) D.p D.q s)) (Fin (rk (CMType H) D.p D.q s))
      (GenField Ω (rk (CMType H) D.p D.q)) := fun s =>
    if Sum.isRight s = true then revInv (genU Ω (rk (CMType H) D.p D.q) s) else genU Ω (rk (CMType H) D.p D.q) s
  have hU : IsGenFam Ω (GenField Ω (rk (CMType H) D.p D.q)) U :=
    GlobalTheory.T.isGenFam_revInv_subfamily Ω _ _ (rk (CMType H) D.p D.q) (genU Ω (rk (CMType H) D.p D.q)) (fun s => Sum.isRight s = true)
      (genU_isGenFam Ω _)
  have hUl : ∀ τ, U (.inl τ) = genU Ω (rk (CMType H) D.p D.q) (.inl τ) := fun τ => if_neg (by simp)
  have hUr : ∀ τ, U (.inr τ) = revInv (genU Ω (rk (CMType H) D.p D.q) (.inr τ)) := fun τ => if_pos (by simp)
  let b : ∀ s, Fin (labelRk D s) → 𝔐'.Li := fun s k => ∑ a, U s a k • j (eb s a)
  have hbW : ∀ τ k, b (.inl τ) k = ∑ a, genU Ω (rk (CMType H) D.p D.q) (.inl τ) a k • j (bW τ a) := fun τ k => by
    show ∑ a, U (.inl τ) a k • j (bW τ a) = _
    rw [hUl]
  have hbO : ∀ τ (k : Fin D.q), b (.inr τ) k = colFrame (fun a => j (v τ a))
      (genU Ω (rk (CMType H) D.p D.q) (.inr τ) : Matrix (Fin D.q) (Fin D.q) _)ᵀ⁻¹ k.rev := fun τ k => by
    show ∑ a : Fin D.q, U (.inr τ) a k • j (v τ a.rev) = _
    rw [hUr]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun a => rfl
  have hb : ∀ s k, b s k = ∑ l, ((A s).map (algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q))) * U s) l k •
      (j.comp j₁) (c₀ s l) := by
    intro s k
    have h1 : ∀ a, j (eb s a) = ∑ l, algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q)) (A s l a) •
        (j.comp j₁) (c₀ s l) := fun a => by
      rw [hAe s a, map_sum]
      exact Finset.sum_congr rfl fun l _ => hext.1 _ _
    show ∑ a, U s a k • j (eb s a) = _
    simp only [h1, Matrix.mul_apply, Matrix.map_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]
  have hsub : ∀ s, (𝔐'.V s).IsFlagVBOn Set.univ (b s) := by
    rintro (τ | τ)
    · rw [show b (.inl τ) = _ from funext (hbW τ)]
      exact hW τ
    · rw [show b (.inr τ) = _ from funext (hbO τ)]
      exact hO' τ
  have hjpt : ∀ e, (𝔐'.M.pt ((j.comp j₁) e)).left ≫ 𝔐'.m.φ = spMap (dualMap 𝔐'.fn) ≫ (M₀.pt e).left := by
    intro e
    show (𝔐'.M.pt (j (j₁ e))).left ≫ _ = _
    rw [hpt, hpt₁ e, ← hι, spMap_dual_comp ι (algebraMap Ω (GenField Ω (rk (CMType H) D.p D.q))), Category.assoc]
  have hgen : letI := 𝔐'.fn.toAlgebra
      GlobalTheory.CompanionTheory.Ar.IsGenericFlag (Ω' := GenField Ω (rk (CMType H) D.p D.q)) (j.comp j₁) V₀ b d := by
    exact gen_of_mat' 𝔐'.Ω₀ Ω (GenField Ω (rk (CMType H) D.p D.q)) ι 𝔐'.fn hι Li₀ 𝔐'.Li (j.comp j₁) _ (labelRk D) V₀ c₀ b U A d
      hc₀ (fun a e => by
        show j (j₁ (a • e)) = 𝔐'.fn a • j (j₁ e)
        rw [hext₁.1, hext.1, ← hι]; rfl)
      (fun s => hext.2 _ _ (hext₁.2 _ _ (hc₀ s).1)) hU hAu hb hC.1 hfin
  have hw : ∀ τ, wBlock (gMat D.p D.q Ω τ) = genU Ω (rk (CMType H) D.p D.q) (.inl τ) := fun τ => by
    ext a b
    exact GenMat.gMat_w Ω τ a b
  have ho : ∀ τ, omBlock (gMat D.p D.q Ω τ) = genU Ω (rk (CMType H) D.p D.q) (.inr τ) := fun τ => by
    ext a b
    exact GenMat.gMat_om Ω τ a b
  refine ⟨{ b := b, sub := hsub, Li₀ := Li₀, M₀ := M₀, j := j.comp j₁, j_pt := hjpt, V₀ := V₀,
            V₀_mem := fun s e => (hV₀ s e).trans (hrefl s (j₁ e)), deg := d, generic := hgen }, rfl,
    fun τ k => ?_, fun τ v' hv' k => ?_⟩
  · rw [hw]
    exact hbW τ k
  · rw [ho, hvu τ v' hv']
    exact hbO τ k
end GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
