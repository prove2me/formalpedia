-- Prove2me | solution 1 for GlobalTheory.ThetaRR.isInvFun_of_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:43:33.134414+00:00
-- url     : https://prove2.me/submissions/111a71a0-463d-4d27-b908-1da595775b53

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
import Definitions.hex_e1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvarianceRationalToRealSymplectic
import Theorems.hex_bf.hex_02.Thm_GlobalTheory_ThetaRR_RatDense_actB_mem_siegel
import Theorems.hex_8d.hex_3b.Thm_GlobalTheory_ThetaRR_RatDense_continuous_act_fderiv
import Theorems.hex_39.hex_4b.Thm_GlobalTheory_dense_rat_symplecticGroup_fin
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaRR
namespace GlobalTheory.ThetaRR
theorem _root_.solution : ∀ (g : ℕ) (F : symMat g → symMat g → Ext (1 + 1)), IsHermFun g F → (∀ γ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g, (∀ i l, ∃ r : ℚ, γ.mat i l = r) → IsInvFun F γ) → ∀ γ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g, IsInvFun F γ := by
  intro g F hF hrat γ s hs v
  have hΦ := RatDense.continuous_act_fderiv hs v
  have hmem : ∀ δ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g,
      (actB δ s, fderiv ℂ (actB δ) s v) ∈ siegel g ×ˢ (univ : Set (symMat g)) :=
    fun δ => ⟨RatDense.actB_mem_siegel δ hs, mem_univ _⟩
  have hc := hF.1.comp_continuous hΦ hmem
  have hcl : IsClosed {δ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g | F (actB δ s) (fderiv ℂ (actB δ) s v) = F s v} :=
    isClosed_eq hc continuous_const
  have hsub : {δ : Matrix.symplecticGroup (Fin g) ℝ |
      ∀ i j, ∃ q : ℚ, (δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) i j = q} ⊆
      {δ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g | F (actB δ s) (fderiv ℂ (actB δ) s v) = F s v} :=
    fun δ hδ => hrat δ hδ s hs v
  exact hcl.closure_subset_iff.2 hsub (GlobalTheory.dense_rat_symplecticGroup_fin g γ)
end GlobalTheory.ThetaRR
