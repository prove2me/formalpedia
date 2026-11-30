-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ShiftPf.shift_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:27:50.629233+00:00
-- url     : https://prove2.me/submissions/e0d92650-1a87-4a80-b75b-77bf3a1ce042

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpecStatement
import Definitions.hex_9c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModuleStatement
import Definitions.hex_0e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLawsStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupTranslateAutomorphismAndMatrixKernel
import Theorems.hex_60.hex_c6.Thm_GlobalTheory_PlaceInt_ShiftPf_evV_hom
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_cpt
import Theorems.hex_45.hex_a1.Thm_GlobalTheory_PlaceInt_ShiftPf_eq_cpt
import Theorems.hex_5b.hex_b5.Thm_GlobalTheory_PlaceInt_ShiftPf_cpt_zero
import Theorems.hex_77.hex_1b.Thm_GlobalTheory_PlaceInt_ShiftPf_sm_shift
import Theorems.hex_d2.hex_1c.Thm_GlobalTheory_PlaceInt_ShiftPf_shift_zero
import Theorems.hex_f6.hex_6b.Thm_GlobalTheory_PlaceInt_ShiftPf_shift_shift
import Theorems.hex_cb.hex_4d.Thm_GlobalTheory_T_maximal_ideal_formal_points_form_module
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ShiftPf
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
variable {d : ℕ} {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.PlaceInt.ShiftPf
theorem _root_.solution (B : FB V d O) {n : ℕ} {α : Fin n → Fin d → V} (hα : ∀ b, Small (α b)) :
    ∃ ψ : PS V n d ≃ₐ[V] PS V n d, ∀ f, shift B.G.F α f = ψ f := by
  have hc : ∀ b, Sm1 (cpt (α b) : Pt V 0 d) := fun b => sm_cpt (hα b)
  have hw : ∀ b, Sm1 (compV (B.A.act (-1)) (cpt (α b) : Pt V 0 d)) := fun b =>
    ((GlobalTheory.T.maximal_ideal_formal_points_form_module V d O B 0 _ _ _ (hc b) (hc b) (hc b)).2.2.2.2.2.2.2 (-1) 0).1
  let β : Fin n → Fin d → V := fun b i =>
    MvPowerSeries.constantCoeff (compV (B.A.act (-1)) (cpt (α b) : Pt V 0 d) i)
  have hβ : ∀ b, Small (β b) := fun b i => hw b i
  have hwβ : ∀ b, (cpt (β b) : Pt V 0 d) = compV (B.A.act (-1)) (cpt (α b)) := fun b => (eq_cpt _).symm
  have h1 : ∀ b, (cpt ((0 : Fin n → Fin d → V) b) : Pt V 0 d) = addV B.G.F (cpt (α b)) (cpt (β b)) := by
    intro b
    rw [hwβ b, (GlobalTheory.T.maximal_ideal_formal_points_form_module V d O B 0 _ _ _ (hc b) (hc b) (hc b)).2.2.2.2.1]
    exact cpt_zero
  have h2 : ∀ b, (cpt ((0 : Fin n → Fin d → V) b) : Pt V 0 d) = addV B.G.F (cpt (β b)) (cpt (α b)) := by
    intro b
    rw [(GlobalTheory.T.maximal_ideal_formal_points_form_module V d O B 0 _ _ _ (sm_cpt (hβ b)) (hc b) (hc b)).2.1]
    exact h1 b
  obtain ⟨ψ, -, hψ⟩ := evV_hom (sm_shift B hα)
  obtain ⟨χ, -, hχ⟩ := evV_hom (sm_shift B hβ)
  refine ⟨AlgEquiv.ofAlgHom ψ χ (AlgHom.ext fun f => ?_) (AlgHom.ext fun f => ?_), fun f => hψ f⟩
  · show ψ (χ f) = f
    rw [← hχ, ← hψ]
    exact (shift_shift B hα hβ h1 f).trans (shift_zero B f)
  · show χ (ψ f) = f
    rw [← hψ, ← hχ]
    exact (shift_shift B hβ hα h2 f).trans (shift_zero B f)
end GlobalTheory.PlaceInt.ShiftPf
