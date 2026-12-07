-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Pos2.sigma_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:55:25.52408+00:00
-- url     : https://prove2.me/submissions/856e5823-d95f-41da-a7b5-252f0959e5b5

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
import Definitions.hex_73.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquivStatement
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_SubquotientBounds_LeOfSubsingletonSubQuot
import Theorems.hex_37.hex_8e.Thm_PositivityTheory_RgUd_Prod_Pos2_isUnitarisable_twist_one
import Theorems.hex_9d.hex_cf.Thm_PositivityTheory_RgUd_Prod_Pos2_cast_cast
import Theorems.hex_cc.hex_5c.Thm_PositivityTheory_RgUd_Prod_Pos2_isSmooth_cast
import Theorems.hex_85.hex_24.Thm_PositivityTheory_RgUd_Prod_Pos2_isIrr_cast
import Theorems.hex_9a.hex_eb.Thm_PositivityTheory_RgUd_Prod_Pos2_isUnit_cast
import Theorems.hex_53.hex_5f.Thm_PositivityTheory_RgUd_Prod_Pos2_isSmooth_derivB
import Theorems.hex_e3.hex_b1.Thm_PositivityTheory_RgUd_Prod_Pos2_isSmooth_tw
import Theorems.hex_c8.hex_6c.Thm_PositivityTheory_RgUd_Prod_Pos2_dpow_eq_one
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_48.hex_5d.Thm_GlobalTheory_CompanionTheory_LeibTrivBlock_dpow_eq_one
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Pos2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle)
namespace PositivityTheory.RgUd.Prod.Pos2
theorem _root_.solution (hT : DerivTop k) (hc : Continuous ψ) (h1 : ψ ≠ 1) {r : ℕ} (π : GRep k r) (hs : IsSmooth π.ρ)
    (hi : π.ρ.IsIrreducible) (hu : IsUnitarisable π.ρ) {h : ℕ} (T : IsTop ψ π h) (hr : 0 < r → 1 ≤ h) (hh : h ≤ r) :
    IsSmooth ((derivB ψ h (π.cast (Nat.sub_add_cancel hh).symm)).tw ((1 - (h : ℝ)) / 2)).ρ ∧
      ((derivB ψ h (π.cast (Nat.sub_add_cancel hh).symm)).tw ((1 - (h : ℝ)) / 2)).ρ.IsIrreducible ∧
      IsUnitarisable ((derivB ψ h (π.cast (Nat.sub_add_cancel hh).symm)).tw ((1 - (h : ℝ)) / 2)).ρ ∧
      Nontrivial ((derivB ψ h (π.cast (Nat.sub_add_cancel hh).symm)).tw ((1 - (h : ℝ)) / 2)).V := by
  set σ := (derivB ψ h (π.cast (Nat.sub_add_cancel hh).symm)).tw ((1 - (h : ℝ)) / 2) with hσ
  suffices hIU : σ.ρ.IsIrreducible ∧ IsUnitarisable σ.ρ by
    exact ⟨isSmooth_tw (isSmooth_derivB ψ h (isSmooth_cast _ hs)) _, hIU.1, hIU.2, T.2.1 _ _⟩
  rw [hσ]
  by_cases h0 : h = 0
  · subst h0
    have hr0 : r - 0 = 0 := by
      by_contra hne
      have := hr (by omega)
      omega
    exact ⟨isIrreducible_twist (isIrr_cast _ hi) _,
      isUnitarisable_twist_one (isUnit_cast _ hu) _ (dpow_eq_one hr0 _)⟩
  · exact hT ψ hc h1 (r - h) h (π.cast (Nat.sub_add_cancel hh).symm) (by omega) (isSmooth_cast _ hs)
      (isIrr_cast _ hi) (isUnit_cast _ hu) (T.2.1 _ _)
      (fun n' h' e2 hlt => by rw [cast_cast]; exact T.2.2 _ _ _ hlt)
end PositivityTheory.RgUd.Prod.Pos2
