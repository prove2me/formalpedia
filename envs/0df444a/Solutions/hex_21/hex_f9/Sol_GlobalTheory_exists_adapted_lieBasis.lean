-- Prove2me | solution 1 for GlobalTheory.exists_adapted_lieBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:12:18.404051+00:00
-- url     : https://prove2.me/submissions/18645c24-d674-45a6-9579-3f6a32947c53

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_dd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueSumSingle
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_cb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAdaptedLieBasis
import Theorems.hex_dd.hex_e0.Thm_GlobalTheory_AdaptedBasis_exists_eigenbasis
import Theorems.hex_8f.hex_91.Thm_GlobalTheory_AdaptedBasis_exists_tangent_action
import Theorems.hex_1a.hex_51.Thm_GlobalTheory_AdaptedBasis_isLieComb_tvec_iff
import Theorems.hex_a8.hex_9e.Thm_GlobalTheory_DetExtend_lieMult_iff_finrank
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_b5.Thm_GlobalTheory_lieMult_of_eigenbasis
import Theorems.hex_6d.hex_55.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_one_left__f4b8b6e904c4
import Theorems.hex_66.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_spec
import Theorems.hex_e3.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_univChartLoc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open ReciprocityTheory.ChartRestriction.G.Chart (tvec)
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (G : Over (Sp K)) [GrpObj G] [IsCommMonObj G] (act : OAct (𝓞 E) G) (ρ : K), Smooth G.hom → DetCond D act (𝟙 (Sp K)) ρ → ∃ (g : ℕ) (v : Fin g → (epsR K ⟶ G)) (ty : Fin g → (𝓞 E →+* K)), IsLieBasis v ∧ (∀ τ : 𝓞 E →+* K, (τ H.rt = ρ → Nat.card {i // ty i = τ} = D.p) ∧ (τ H.rt ≠ ρ → Nat.card {i // ty i = τ} = D.q)) ∧ ∀ a j, IsLieComb (fun i => Matrix.diagonal (fun i => ty i a) i j) v (v j ≫ act.act a) := by
  intro E _ _ _ H D K _ _ _ G _ _ act ρ hsm hdet
  unfold DetCond at hdet
  obtain ⟨n, x, hx⟩ := Chart.univChartLoc G
  obtain ⟨r, hr⟩ := GlobalTheory.AdaptedBasis.exists_tangent_action hx act
  obtain ⟨g, b, ty, hb⟩ := GlobalTheory.AdaptedBasis.exists_eigenbasis (E := E) r
  have : ∀ a, IsMonHom (act.act a) := act.hom
  have hT : ∀ w : epsR K ⟶ G, IsTangent w ↔ Chart.IsTan w := by
    intro w
    unfold IsTangent Chart.IsTan
    have e1 : (Chart.spMap (Chart.fstD K)).left = spMap (TrivSqZeroExt.fstHom K K K).toRingHom := rfl
    have e2 : (Chart.sp (R₀ := K) K).hom = 𝟙 _ := by
      first
      | rfl
      | (unfold Chart.sp; simp)
      | (simp [Chart.sp, Algebra.id.map_eq_id])
    constructor
    · intro h
      apply Over.OverMorphism.ext
      rw [Over.comp_left, Chart.one_left', e1, h, e2, Category.id_comp]
    · intro h
      have h' := congrArg Over.Hom.left h
      rw [Over.comp_left, Chart.one_left', e1, e2, Category.id_comp] at h'
      exact h'
  have hcomb : ∀ a j, IsLieComb (fun i => Matrix.diagonal (fun i => ty i a) i j)
      (fun i => tvec (x := x) (b i)) (tvec (x := x) (b j) ≫ act.act a) := by
    intro a j
    rw [← hr, hb, GlobalTheory.AdaptedBasis.isLieComb_tvec_iff hx]
    simp [Matrix.diagonal_apply, ite_smul]
  have hex : ∀ w : epsR K ⟶ G, Chart.IsTan w → ∃ c, w = tvec (x := x) c := by
    intro w hw
    exact ⟨Chart.tcoord hx w hw, Chart.tcoord_spec hx w hw⟩
  have hbasis : IsLieBasis (fun i => tvec (x := x) (b i)) := by
    unfold IsLieBasis
    refine ⟨fun i => (hT _).2 (Chart.isTan_tvec hx (b i)), fun w hw => ?_⟩
    obtain ⟨c, rfl⟩ := hex w ((hT w).1 hw)
    refine ⟨fun i => b.repr c i, ?_, fun e he => ?_⟩
    · show IsLieComb (fun i => b.repr c i) (fun i => tvec (x := x) (b i)) (tvec (x := x) c)
      rw [GlobalTheory.AdaptedBasis.isLieComb_tvec_iff hx]
      exact (b.sum_repr c).symm
    · have he' : IsLieComb e (fun i => tvec (x := x) (b i)) (tvec (x := x) c) := he
      rw [GlobalTheory.AdaptedBasis.isLieComb_tvec_iff hx] at he'
      funext i
      rw [he', b.repr_sum_self]
  have heig : ∀ i a, ((fun i => tvec (x := x) (b i)) i ≫ act.act a).left =
      spMap (epsScale (ty i a)) ≫ ((fun i => tvec (x := x) (b i)) i).left := by
    intro i a
    show (tvec (x := x) (b i) ≫ act.act a).left = spMap (epsScale (ty i a)) ≫ (tvec (x := x) (b i)).left
    rw [← hr, hb, Chart.tvec_smul hx, Over.comp_left]
    all_goals rfl
  have hmult := GlobalTheory.lieMult_of_eigenbasis K (𝓞 E) G act g _ ty hsm hbasis heig
  refine ⟨g, fun i => tvec (x := x) (b i), ty, hbasis, fun τ => ⟨fun h1 => ?_, fun h2 => ?_⟩, hcomb⟩
  · exact ((GlobalTheory.DetExtend.lieMult_iff_finrank act hx τ _).1 (hmult τ)).symm.trans
      ((GlobalTheory.DetExtend.lieMult_iff_finrank act hx τ _).1 ((hdet τ).1 h1))
  · exact ((GlobalTheory.DetExtend.lieMult_iff_finrank act hx τ _).1 (hmult τ)).symm.trans
      ((GlobalTheory.DetExtend.lieMult_iff_finrank act hx τ _).1 ((hdet τ).2 h2))
end GlobalTheory
