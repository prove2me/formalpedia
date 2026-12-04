-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LimLift.mapH_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:07:59.826206+00:00
-- url     : https://prove2.me/submissions/08c81996-5d85-4967-89de-405775304137

import Mathlib
import Definitions.hex_d4.hex_86.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SEqOne
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_70.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparison
import Theorems.hex_cb.hex_4f.Thm_GlobalTheory_CompanionTheory_LimLift_cls_congr
import Theorems.hex_05.hex_79.Thm_CrystallineSemistableComparison_Auxff_cls_congr
import Theorems.hex_06.hex_15.Thm_CrystallineSemistableComparison_CechClassBoundaries_cyc
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_ab.hex_d6.Thm_P2M_CrystallineSemistableComparison_CechClassBoundaries_mapH_cls__6915a647022c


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimLift
open CrystallineSemistableComparison.CechClassBoundaries
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.LimLift
theorem _root_.solution {K L M : Cx.{1} R} (r : Cx.Hom K L (RingHom.id R)) (r' : Cx.Hom K M (RingHom.id R))
    (t : Cx.Hom L M (RingHom.id R)) (j : ℕ) (h : ∀ x, t.f j (r.f j x) = r'.f j x) (z : K.H j) :
    t.mapH j (r.mapH j z) = r'.mapH j z := by
  obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K j).1 z
  rw [mapH_cls' r a ha (cyc r a ha), mapH_cls' t _ _ (cyc t _ (cyc r a ha)), mapH_cls' r' a ha (cyc r' a ha)]
  exact cls_congr (h a) _ _
end GlobalTheory.CompanionTheory.LimLift
