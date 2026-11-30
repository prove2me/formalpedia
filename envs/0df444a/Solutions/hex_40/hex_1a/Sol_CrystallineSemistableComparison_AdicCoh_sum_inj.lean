-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.sum_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:23:51.464982+00:00
-- url     : https://prove2.me/submissions/4f4d5706-c042-42ae-8a44-2303c5b68035

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_b8.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupCastRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable (l : ℕ) [Fact l.Prime]
variable {l} {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (l)
namespace CrystallineSemistableComparison.AdicCoh
theorem _root_.solution (hI : ZIn) {X : Scheme.{0}} {r : ℕ} {Y : Fin r → Scheme.{0}} (j : ∀ s, Y s ⟶ X) (hj : IsSum j) (n i : ℤ)
    (x : Hl l (sch.obj X) n i) (h : ∀ s, pullHl l (sch.map (j s)) n i x = 0) : x = 0 := by
  apply Subtype.ext
  funext k
  refine (hI.sum (ZMod (l ^ k)) (tw (l ^ k) i) j hj n).1 (funext fun s => ?_)
  change pull _ _ _ n (x.1 k) = pull _ _ _ n 0
  rw [map_zero]
  exact congrArg (fun z : Hl l (sch.obj (Y s)) n i => z.1 k) (h s)
end CrystallineSemistableComparison.AdicCoh
