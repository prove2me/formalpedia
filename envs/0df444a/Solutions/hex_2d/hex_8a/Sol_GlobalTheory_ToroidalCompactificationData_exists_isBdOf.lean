-- Prove2me | solution 1 for GlobalTheory.ToroidalCompactificationData.exists_isBdOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:17:30.298652+00:00
-- url     : https://prove2.me/submissions/3d0f7a57-962b-4a72-940d-3d01b20dc364

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPositiveHermitianFormDomainStatement
import Definitions.hex_0d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KaehlerPotentialComparisonDomainStatement
import Definitions.hex_ee.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricPullbackGramAndInvarianceStatement
import Definitions.hex_1f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricsSmoothStatement
import Definitions.hex_9e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeNormSmoothStatement
import Definitions.hex_dc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundaryOfTorusData
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_dc.hex_09.Thm_GlobalTheory_HodgeDomain_BdData_met_posDef
import Theorems.hex_77.hex_12.Thm_GlobalTheory_ShFam_FinalTheorems_not_liesIn_toCpt
import Theorems.hex_38.hex_64.Thm_GlobalTheory_ShFam_FinalTheorems_toCpt_moeb
import Theorems.hex_b4.hex_d4.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_nrm_pos
import Theorems.hex_92.hex_04.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_met_posDef
import Theorems.hex_1e.hex_99.Thm_GlobalTheory_T_exists_positive_hermitian_form_domain
import Theorems.hex_94.hex_9c.Thm_GlobalTheory_T_hodge_metrics_smooth
import Theorems.hex_6f.hex_6e.Thm_GlobalTheory_T_hodge_norm_smooth
import Theorems.hex_2f.hex_e3.Thm_GlobalTheory_T_kaehler_potential_comparison_domain
import Theorems.hex_96.hex_f7.Thm_GlobalTheory_T_metric_pullback_gram_and_invariance
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
namespace GlobalTheory.ToroidalCompactificationData
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (x : ToroidalCompactificationData s), ∃ B, IsBdOf x L B := by
  intro D A N j S κ s L x
  choose a h1 h2 h3 h4 using fun k => GlobalTheory.T.exists_positive_hermitian_form_domain D A N j S κ s L k x
  refine ⟨fun k => ⟨x.m, fun i z => x.nrm κ.σ₀ i (s.toCpt L k z), fun i z _ => x.nrm_pos (s.not_liesIn_toCpt L k z) i,
    fun i z _ => ((x.nrm_div _ i).1 _).2, GlobalTheory.T.hodge_norm_smooth D A N j S κ s L k x, fun i g hg z hz => by rw [s.toCpt_moeb L k hg hz],
    a k, h1 k, h2 k, h3 k, (GlobalTheory.T.kaehler_potential_comparison_domain D A N j S κ s L k x (a k) (h1 k) (h4 k)).1, x.cst, x.cst_pos,
    (GlobalTheory.T.kaehler_potential_comparison_domain D A N j S κ s L k x (a k) (h1 k) (h4 k)).2, x.metW L k, x.metOm L k,
    fun z _ t => (x.met_posDef L k z t).1, fun z _ t => (x.met_posDef L k z t).2,
    fun t => (GlobalTheory.T.hodge_metrics_smooth D A N j S κ s L k x t).1, fun t => (GlobalTheory.T.hodge_metrics_smooth D A N j S κ s L k x t).2,
    fun g hg z hz t => ((GlobalTheory.T.metric_pullback_gram_and_invariance D A N j S κ s L k x).2 g hg z hz t).1,
    fun g hg z hz t => ((GlobalTheory.T.metric_pullback_gram_and_invariance D A N j S κ s L k x).2 g hg z hz t).2⟩,
    fun _ => rfl, fun _ _ _ _ => rfl, h4, fun _ => rfl, fun k f t => ((GlobalTheory.T.metric_pullback_gram_and_invariance D A N j S κ s L k x).1 f t).1,
    fun k f t => ((GlobalTheory.T.metric_pullback_gram_and_invariance D A N j S κ s L k x).1 f t).2⟩
end GlobalTheory.ToroidalCompactificationData
