-- Prove2me | solution 1 for PositivityTheory.HtPt.Mb.LFlatten.Flatten.vb_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:52:04.97713+00:00
-- url     : https://prove2.me/submissions/b89183b5-0669-4f21-96e8-cd6b60d18f54

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a4.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_McCramer
import Definitions.hex_43.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLPulllocCentre
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_4a.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaSerre
import Definitions.hex_33.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFlatten
import Theorems.hex_18.hex_9b.Thm_PositivityTheory_HtPt_Mb_LFlatten_Flatten_det_smul_cols
import Theorems.hex_93.hex_1d.Thm_PositivityTheory_HtPt_Mb_LFlatten_Flatten_span_val_eq_iff
import Theorems.hex_f2.hex_72.Thm_PositivityTheory_HtPt_Mb_LFlatten_Flatten_span_image_span
import Theorems.hex_d1.hex_1b.Thm_PositivityTheory_HtPt_Mb_LFlatten_Flatten_ext_basis
import Theorems.hex_92.hex_f9.Thm_PositivityTheory_HtPt_Mb_LFlatten_Flatten_reg_near
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b1.hex_7b.Thm_PositivityTheory_HtPt_Mb_LCentre_Centre_exists_centre
import Theorems.hex_a4.hex_3e.Thm_PositivityTheory_HtPt_Mb_pullloc_centre
import Theorems.hex_ba.hex_ea.Thm_PositivityTheory_HtPt_Mc_cramer_sub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LFlatten PositivityTheory.HtPt.Mb.LFlatten.Flatten
namespace PositivityTheory.HtPt.Mb.LFlatten.Flatten
theorem _root_.solution {o : Type} [CommRing o] {Ω : Type} [Field Ω] [Algebra o Ω] {κ : Type} [Finite κ] {x : κ → Ω}
    (M : PModel o x) {E : Type} [AddCommGroup E] [Module Ω E] (L : Lat M.ξ E) (V : Submodule Ω E)
    (hcoh : L.IsCohOn Set.univ) {d n r : ℕ} (b₀ : Module.Basis (Fin r) Ω V) (z : Fin n → V)
    (hz : ∀ c (p : Cpt M.ξ), InChart M.ξ x c p →
      L p = Submodule.span (regAt M.ξ p) (Set.range fun k => (x c ^ d)⁻¹ • (z k : E)))
    {X' : Scheme.{0}} {Ω' : Type} [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (i : Ω →+* Ω')
    {F : Type} [AddCommGroup F] [Module Ω' F] (j : E →+ F) (hj : IsExtOver i j) :
    (L.pullLoc ξ' i j).IsVBOn
      {p' | p' ∈ ctrSet o x i ξ' ∧ ∃ l, InChart ξ' (fun l => i (b₀.det (z ∘ l))) l p'} r
      (Submodule.span Ω' (j '' (V : Set E))) := by
  obtain ⟨b', J, hJ, hdetJ⟩ := ext_basis i j hj V b₀
  intro p' hp'
  obtain ⟨hp'c, l, hl⟩ := hp'
  obtain ⟨p₀, ⟨hreg, -⟩, -, -⟩ :=
    PositivityTheory.HtPt.Mb.LCentre.Centre.exists_centre o Ω κ x M X' Ω' ξ' i p' hp'c
  obtain ⟨c, hc⟩ := M.tie.cover p₀
  have hxc : x c ≠ 0 := hc.1
  obtain ⟨U, hpU, hU⟩ := reg_near ξ' p'
    (Sum.elim (fun c' : Fin r → Fin n => i (b₀.det (z ∘ c')) / i (b₀.det (z ∘ l)))
      (fun k : κ => i (x k / x c)))
    (by
      rintro (c' | k)
      · exact hl.2 c'
      · exact hreg _ (hc.2 k))
  let w : Fin n → Submodule.span Ω' (j '' (V : Set E)) := fun k => i (x c ^ d)⁻¹ • J (z k)
  have hcoe : ∀ k, ((w k : Submodule.span Ω' (j '' (V : Set E))) : F) = i (x c ^ d)⁻¹ • j (z k) := by
    intro k
    simp only [w, Submodule.coe_smul, hJ]
  have hdw : ∀ c' : Fin r → Fin n, b'.det (w ∘ c') = i (x c ^ d)⁻¹ ^ r * i (b₀.det (z ∘ c')) := by
    intro c'
    rw [← hdetJ]
    exact det_smul_cols b' (i (x c ^ d)⁻¹) (J ∘ (z ∘ c'))
  have hit : i (x c ^ d)⁻¹ ^ r ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero i).2 (inv_ne_zero (pow_ne_zero _ hxc)))
  have hwl : b'.det (w ∘ l) ≠ 0 := by
    rw [hdw]
    exact mul_ne_zero hit hl.1
  have hratio : ∀ c' : Fin r → Fin n, b'.det (w ∘ c') / b'.det (w ∘ l) =
      i (b₀.det (z ∘ c')) / i (b₀.det (z ∘ l)) := by
    intro c'
    rw [hdw, hdw, mul_div_mul_left _ _ hit]
  have hbasis : Submodule.span Ω' (Set.range (w ∘ l)) = ⊤ := by
    exact ((Module.Basis.is_basis_iff_det b').2 (isUnit_iff_ne_zero.2 hwl)).2
  refine ⟨U, hpU, fun k => i (x c ^ d)⁻¹ • j (z (l k)), ?_, ?_⟩
  · have e1 : (Set.range fun k => i (x c ^ d)⁻¹ • j (z (l k))) =
        (Submodule.span Ω' (j '' (V : Set E))).subtype '' Set.range (w ∘ l) := by
      rw [← Set.range_comp]
      congr 1
      funext k
      exact (hcoe (l k)).symm
    rw [e1, ← Submodule.map_span, hbasis, Submodule.map_subtype_top]
  · intro q' hq' hqU
    obtain ⟨hq'c, -⟩ := hq'
    obtain ⟨q₀, hq₀, -, hchart⟩ :=
      PositivityTheory.HtPt.Mb.LCentre.Centre.exists_centre o Ω κ x M X' Ω' ξ' i q' hq'c
    have hqa := hU q' hqU
    have hq0 : InChart M.ξ x c q₀ := hchart c hxc fun k => hqa (Sum.inr k)
    have hcr := PositivityTheory.HtPt.Mc.cramer_sub Ω' _ (regAt ξ' q') r b' (Fin n) w l hwl
      (fun c' => by rw [hratio]; exact hqa (Sum.inl c'))
    show LinearIndependent Ω' _ ∧ _
    refine ⟨?_, ?_⟩
    · have h5 := hcr.1.map' (Submodule.span Ω' (j '' (V : Set E))).subtype (Submodule.ker_subtype _)
      have e4 : (fun k => i (x c ^ d)⁻¹ • j (z (l k))) =
          ⇑(Submodule.span Ω' (j '' (V : Set E))).subtype ∘ w ∘ l := by
        funext k
        exact (hcoe (l k)).symm
      rw [e4]
      exact h5
    · rw [PositivityTheory.HtPt.Mb.pullloc_centre o Ω κ x M E L X' Ω' ξ' i F j q₀ q' hcoh hq₀, hz c q₀ hq0,
        span_image_span i j hj.1 (regAt M.ξ q₀) (regAt ξ' q') hq₀.1, ← Set.range_comp]
      have e2 := (span_val_eq_iff (regAt ξ' q') (Submodule.span Ω' (j '' (V : Set E))) w (w ∘ l)).2 hcr.2
      have e3 : (⇑j ∘ fun k => (x c ^ d)⁻¹ • (z k : E)) = fun k => ((w k : _) : F) := by
        funext k
        rw [hcoe]
        exact hj.1 _ _
      rw [e3, e2]
      simp only [Function.comp_apply, hcoe]
end PositivityTheory.HtPt.Mb.LFlatten.Flatten
