-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationCompact.bdd_XQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:01:05.512161+00:00
-- url     : https://prove2.me/submissions/b0ae9f83-a1f2-4012-b2ab-3980388b61c3

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d7.hex_e6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
import Theorems.hex_06.hex_1e.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_bdd_appLE
import Theorems.hex_98.hex_3d.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_bdd_rat
import Theorems.hex_8b.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_toXQ_fst
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.TorusUnif.toXQ_fst
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationCompact
open GlobalTheory.CompanionTheory.Ar.RootHt
namespace PositivityTheory.Xgn.TorusUniformizationCompact
theorem _root_.solution {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) {β : Type} {F : Filter β}
    {p : β → (Sp ℂ ⟶ XQ X)} (h : ∀ t, t ∈ bdd F (fun i => p i ≫ XQ.fst X) U) (t : Γ(XQ X, XQ.fst X ⁻¹ᵁ U)) :
    t ∈ bdd F p (XQ.fst X ⁻¹ᵁ U) := by
  have H : IsPullback (XQ.fst X) (XQ.snd X) (toZ X) (toZ (Sp ℚ)) := IsPullback.of_hasPullback _ _
  have hI := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := ⊤) (UX := U) (UY := XQ.fst X ⁻¹ᵁ U)
    le_top le_top (by simp) (isAffineOpen_top _) (isAffineOpen_top _) hU
  have hP := (isIso_pushoutSection_iff H _ _ _).1 hI
  have hc := CommRingCat.closure_range_union_range_eq_top_of_isPushout hP
  have : (⊤ : Subring _) ≤ bdd F p (XQ.fst X ⁻¹ᵁ U) := by
    rw [← hc, Subring.closure_le]
    rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact bdd_appLE _ _ (h s)
    · exact bdd_appLE _ _ (bdd_rat s)
  exact this trivial
end PositivityTheory.Xgn.TorusUniformizationCompact
