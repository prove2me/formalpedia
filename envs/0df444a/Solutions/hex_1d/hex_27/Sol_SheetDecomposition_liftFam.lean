-- Prove2me | solution 1 for SheetDecomposition.liftFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:20:43.517864+00:00
-- url     : https://prove2.me/submissions/5e57fdc8-fbef-450a-ae01-93a7adf57f09

import Definitions.hex_da.hex_48.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVecA
import Definitions.hex_7d.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyPeriodRiemannLattice
import Definitions.hex_f1.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTangentVectorsAffineOpen
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_82.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModelOfIsLieBasis
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Theorems.hex_76.hex_df.Thm_SheetDecomposition_vecHolPre
import Theorems.hex_32.hex_d5.Thm_SheetDecomposition_vecSlice
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_31.hex_87.Thm_GlobalTheory_FibreUnif_isHolTo_of_isPullback
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_12.hex_68.Thm_GlobalTheory_HolPeriods_isHolTo_congr
import Theorems.hex_f2.hex_f1.Thm_GlobalTheory_HolTorsion_isHolTo_congr
import Theorems.hex_42.hex_32.Thm_GlobalTheory_HolTorsion_isHolTo_of_isPullback
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_LocLift_isHolTo_congr
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_6f.hex_07.Thm_PositivityTheory_HtPt_Htat_Lie_SmChart_base
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_63.hex_d9.Thm_SheetDecomposition_GoodExp_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.VerticalDeriv GlobalTheory.FibreDeriv
namespace SheetDecomposition
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
    {t' : SAB H X'} {f : X' ⟶ X} {n g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ] (m : SABMap t' t f)
    {V : Set (Fin n → ℂ)} (hV : IsOpen V) {t₀ : Fin n → ℂ} (ht₀ : t₀ ∈ V) {R : (Fin n → ℂ) → RiemLat E g Λ}
    {h : (Fin n → ℂ) → (Fin g → ℂ) → Fin g → ℂ} {z : (Fin n → ℂ) → (Sp ℂ ⟶ X')} {z₀ : (Fin n → ℂ) → (Sp ℂ ⟶ X)}
    (hz : IsHolTo V z) (hf : ∀ b ∈ V, z b ≫ f = z₀ b) {e : (Fin n → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ t.G.left)}
    (he : IsHolTo (V ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => e bz.1 bz.2))
    (G : ∀ b ∈ V, GoodExp t (z₀ b) (R b) (h b) (e b)) :
    ∃ e' : (Fin n → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ t'.G.left),
      IsHolTo (V ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => e' bz.1 bz.2) ∧
      ∀ b ∈ V, GoodExp t' (z b) (R b) (h b) (e' b) := by
  classical
  have p := m.cart.1
  have ex : ∀ b ∈ V, ∀ ζ, ∃ e' : Sp ℂ ⟶ t'.G.left, e' ≫ m.φ = e b ζ ∧ e' ≫ t'.G.hom = z b := fun b hb ζ =>
    ⟨p.lift (e b ζ) (z b) (((G b hb).vert ζ).trans (hf b hb).symm), p.lift_fst _ _ _, p.lift_snd _ _ _⟩
  haveI : Nonempty (Sp ℂ ⟶ t'.G.left) := ⟨(ex t₀ ht₀ 0).choose⟩
  choose! e' a₁ b₁ using ex
  have base : IsHolTo (V ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => z bz.1) :=
    vecHolPre (φ := Prod.fst) hz (hV.prod isOpen_univ) (by fun_prop) fun b hb => hb.1
  have hE : IsHolTo (V ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => e' bz.1 bz.2) :=
    GlobalTheory.HolTorsion.isHolTo_of_isPullback p (GlobalTheory.HolTorsion.isHolTo_congr he fun b hb => a₁ b.1 hb.1 b.2)
      (GlobalTheory.HolTorsion.isHolTo_congr base fun b hb => b₁ b.1 hb.1 b.2)
  exact ⟨e', hE, fun b hb => (G b hb).pull m (hf b hb) (vecSlice hE hb) (a₁ b hb) (b₁ b hb)⟩
end SheetDecomposition
