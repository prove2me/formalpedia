-- Prove2me | solution 1 for GlobalTheory.T.chart_property_propagates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:44:32.353796+00:00
-- url     : https://prove2.me/submissions/da52df3b-5e0c-4467-acac-8afab31876e4

import Mathlib
import Definitions.hex_7c.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartPropertyPropagates
import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_81.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartPropertyPropagatesStatement
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_CompanionTheory_ConeSite_wK_rel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {N m : ℕ}
    (i : X ⟶ PSpace K N) (y : Fin m → MvPolynomial (Fin (N + 1)) K) (s : ℕ) (k : Fin m) ⦃T T' : Thick (smFun X q)⦄,
    (T ⟶ T') → wK q i y s k T → (∃ β, wK q i y s β T') → wK q i y s k T' := by
  first | exact @GlobalTheory.CompanionTheory.ConeSite.wK_rel | exact GlobalTheory.CompanionTheory.ConeSite.wK_rel | (intros; apply GlobalTheory.CompanionTheory.ConeSite.wK_rel <;> assumption)
end _root_.GlobalTheory.T
