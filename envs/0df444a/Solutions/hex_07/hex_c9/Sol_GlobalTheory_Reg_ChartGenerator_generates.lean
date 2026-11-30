-- Prove2me | solution 1 for GlobalTheory.Reg.ChartGenerator.generates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:46:15.293838+00:00
-- url     : https://prove2.me/submissions/99ff4351-35d2-4353-9b41-8d7c2a1461a0

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_55.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFibreSectionNowhereZeroOfPullbackTriple
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSecPullNonzeroOnFibres
import Definitions.hex_1d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartGeneratorPullbackGeneratesFibre
import Theorems.hex_8d.hex_fb.Thm_GlobalTheory_Reg_ChartGenerator_gs_eq_near
import Theorems.hex_5a.hex_df.Thm_GlobalTheory_Reg_ChartGenerator_generates_stalk
import Theorems.hex_63.hex_c7.Thm_GlobalTheory_SectionBaseChange_existsUnique_of_local
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_ce.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_eq_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.ChartGenerator
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 GlobalTheory.SectionBaseChange GlobalTheory.SecTransport GlobalTheory.Frames
namespace GlobalTheory.Reg.ChartGenerator
theorem _root_.solution (hT : SecTwistSt) {S : Scheme.{0}} (P : PolAV S) {R' : Type} [CommRing R']
    {t : Sp R' ⟶ S} {X' : Scheme.{0}} {q : X' ⟶ Sp R'} {φ : X' ⟶ P.A.left} (hφ : IsPullback φ q P.A.hom t) {L' : LB X'}
    (hL' : L'.IsLB) (hw : LBIso L' (P.L.pull φ)) (θ : L'.Sec) (hθ : ∀ y : Sp R', ∃ x : X', q x = y ∧ x ∈ nonzeroLocus θ)
    (s : L'.Sec) : ∃! a : R', ∀ i, s.f i = constFn q _ a * θ.f i := by
  have H := generates_stalk hT P hφ hL' hw θ hθ s
  have hpr : IsProper q := MorphismProperty.of_isPullback (P := @IsProper) hφ P.isAb.proper
  let Rel : ∀ U : (Sp R').Opens, Γ(Sp R', U) → Prop := fun U a => ∀ k, ∀ x ∈ L'.U k, q x ∈ U →
    gs (𝟙 X') x _ (s.f k) = gs q x U a * gs (𝟙 X') x _ (θ.f k)
  have hres : ∀ (U W : (Sp R').Opens) (h : U ≤ W) (a : Γ(Sp R', W)), Rel W a → Rel U (resG _ h a) :=
    fun U W h a ha k x hk hx => (ha k x hk (h hx)).trans (congrArg₂ (· * ·) (gs_res q x h hx a).symm rfl)
  have main : ∃! a, Rel ⊤ a := by
    refine existsUnique_of_local Rel (fun U => ∃ a, Rel U a) (fun p W hp => ?_) hres (fun a h k x hk _ => ?_) ?_
    · obtain ⟨U, a, hU, ha⟩ := (H p).1
      have near : ∀ x : X', q x = p → ∃ V : X'.Opens, x ∈ V ∧ ∀ y ∈ V, ∀ k, y ∈ L'.U k →
          gs (𝟙 X') y _ (s.f k) = gs q y U a * gs (𝟙 X') y _ (θ.f k) := fun x hx => by
        obtain ⟨k, hk⟩ := exists_chart hL' x
        have v : ∀ y ∈ L'.U k ⊓ q ⁻¹ᵁ U, gs (𝟙 X') y (L'.U k ⊓ q ⁻¹ᵁ U) (q.appLE U _ inf_le_right a *
            resG X' inf_le_left (θ.f k)) = gs q y U a * gs (𝟙 X') y _ (θ.f k) := fun y hy =>
          (gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·) ((gs_appLE q U _ inf_le_right (𝟙 _) y hy a).trans
            (by rw [Category.id_comp])) (gs_res _ y inf_le_left hy _))
        have hm : x ∈ L'.U k ⊓ q ⁻¹ᵁ U := ⟨hk, show q x ∈ U from hx ▸ hU⟩
        obtain ⟨V, hV, le, hV'⟩ := gs_eq_near hm (a := resG X' inf_le_left (s.f k))
          (((gs_res _ x inf_le_left hm _).trans (ha k x hk hx)).trans (v x hm).symm)
        refine ⟨V, hV, fun y hy k' hk' => ?_⟩
        have e := ((gs_res (𝟙 X') y inf_le_left (le hy) _).symm.trans (hV' y hy)).trans (v y (le hy))
        rw [gs_compat s (𝟙 X') y hk' (le hy).1, gs_compat θ (𝟙 X') y hk' (le hy).1, e, mul_left_comm]
      choose V hV hV' using near
      let O : X'.Opens := ⨆ x : {x : X' // q x = p}, V x.1 x.2
      have cl : IsClosed (q '' (O : Set X')ᶜ) := q.isClosedMap _ O.isOpen.isClosed_compl
      let W' : (Sp R').Opens := ⟨(q '' (O : Set X')ᶜ)ᶜ, cl.isOpen_compl⟩
      have hp' : p ∈ W' := by
        rintro ⟨x, hx, e⟩
        exact hx (Opens.mem_iSup.2 ⟨⟨x, e⟩, hV x e⟩)
      refine ⟨W ⊓ (W' ⊓ U), inf_le_left, ⟨hp, hp', hU⟩, resG _ (inf_le_right.trans inf_le_right) a, fun k x hk hx => ?_⟩
      have hO : x ∈ O := by
        by_contra hn
        exact hx.2.1 ⟨x, hn, rfl⟩
      obtain ⟨z, hz⟩ := Opens.mem_iSup.1 hO
      exact (hV' z.1 z.2 x hz k hk).trans (congrArg₂ (· * ·) (gs_res q x _ hx a).symm rfl)
    · obtain ⟨U, hU, h'⟩ := h (q x)
      exact (h' k x hk hU).trans (congrArg₂ (· * ·) (gs_res q x le_top hU a) rfl)
    · rintro U ⟨a, ha⟩
      exact ⟨a, ha, fun a' ha' => fn_ext fun p hp => (H p).2 U a' a hp ha' ha⟩
  have bij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R')).inv
  obtain ⟨r, hr, hu⟩ := main
  obtain ⟨a, rfl⟩ := bij.2 r
  exact ⟨a, (sec_eq_iff _ _ _ _).2 fun k x hk => hr k x hk trivial,
    fun a' ha' => bij.1 (hu _ fun k x hk _ => (sec_eq_iff _ _ _ _).1 ha' k x hk)⟩
end GlobalTheory.Reg.ChartGenerator
