-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.mulc_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:25.757163+00:00
-- url     : https://prove2.me/submissions/989524cf-0348-47e2-8c0b-948bd1e4f6d3

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]
namespace GlobalTheory.CompanionTheory.TowFlat
theorem _root_.solution (l : ℕ) (K : Cx.{1} W) {a c : ℕ} (h : a ≤ c) (hk : ∀ i (x : K.X i), ((l : W) ^ c) • x = 0)
    (i : ℕ) (x : K.X i) : (mulc l K h hk).f i (Submodule.Quotient.mk x) = ((l : W) ^ (c - a)) • x := rfl
end GlobalTheory.CompanionTheory.TowFlat
