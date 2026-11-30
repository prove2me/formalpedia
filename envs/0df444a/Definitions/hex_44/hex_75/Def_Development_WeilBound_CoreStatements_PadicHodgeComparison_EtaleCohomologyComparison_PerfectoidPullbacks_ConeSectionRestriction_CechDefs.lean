-- Prove2me | Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:05:22.284424+00:00
-- url     : https://prove2.me/theorems/447515f4-6563-5710-a586-30d8f0df2336
-- title:
--   Cech Defs
-- statement:
--   Definitions and structural lemmas for Cech Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/CechDefs.lean

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory
namespace CrystallineSemistableComparison.Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
def cupPowC (A : C ⥤ CommAlgCat.{0} R) (z : CH.Cn (CH.modF A) 2) : ∀ k : ℕ, CH.Cn (CH.modF A) (2 * k)
  | 0 => fun s => (1 : A.obj (s.obj (Fin.last _)))
  | k + 1 => (CH.mulP A).cupC (by omega) (cupPowC A z k) z
def cupListC (A : C ⥤ CommAlgCat.{0} R) : ∀ {k : ℕ}, (Fin k → CH.Cn (CH.modF A) 1) → CH.Cn (CH.modF A) k
  | 0, _ => fun s => (1 : A.obj (s.obj (Fin.last _)))
  | k + 1, ℓ => (CH.mulP A).cupC (by omega) (cupListC A fun i => ℓ (Fin.castSucc i)) (ℓ (Fin.last k))
def resZ (A : C ⥤ CommAlgCat.{0} R) (U : ObjectProperty C) {k : ℕ} (b : CH.Cn (CH.modF A) k) :
    CH.Cn (CH.modF (U.ι ⋙ A)) k :=
  fun σ => b (σ ⋙ U.ι)
def resB (A : C ⥤ CommAlgCat.{0} R) {U V : ObjectProperty C} (h : V ≤ U) {k : ℕ} (b : CH.Cn (CH.modF (U.ι ⋙ A)) k) :
    CH.Cn (CH.modF (V.ι ⋙ A)) k :=
  fun σ => b (σ ⋙ ObjectProperty.ιOfLE h)
end CrystallineSemistableComparison.Pb


