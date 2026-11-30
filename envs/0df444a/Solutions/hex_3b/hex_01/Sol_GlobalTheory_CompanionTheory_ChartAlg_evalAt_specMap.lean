-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartAlg.evalAt_specMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:41:34.843298+00:00
-- url     : https://prove2.me/submissions/3433b8f1-97d6-4dc6-9064-83f2df51788b

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Theorems.hex_51.hex_db.Thm_GlobalTheory_CompanionTheory_ChartAlg_evalAt_fromSpec
import Theorems.hex_fd.hex_7a.Thm_GlobalTheory_CompanionTheory_ChartAlg_top_le_fromSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {O : Type} [CommRing O] {X : Scheme.{0}} {V : X.Opens}
namespace GlobalTheory.CompanionTheory.ChartAlg
theorem _root_.solution (hV : IsAffineOpen V) {B : Type} [CommRing B] (g : Γ(X, V) →+* B)
    (y : Spec (CommRingCat.of B) ⟶ X) (e : y = Spec.map (CommRingCat.ofHom g) ≫ hV.fromSpec)
    (h : ⊤ ≤ y ⁻¹ᵁ V) : GlobalTheory.Cris.evalAt y V h = g := by
  subst e
  refine RingHom.ext fun a => ?_
  have := evalAt_map (B := Γ(X, V)) (B' := CommRingCat.of B) (CommRingCat.ofHom g) hV.fromSpec (top_le_fromSpec hV) h a
  rw [this]
  change g _ = g a
  rw [evalAt_fromSpec]
end GlobalTheory.CompanionTheory.ChartAlg
