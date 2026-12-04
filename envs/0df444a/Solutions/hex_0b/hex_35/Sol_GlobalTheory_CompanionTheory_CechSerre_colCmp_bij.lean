-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.colCmp_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:55:58.120647+00:00
-- url     : https://prove2.me/submissions/ce70f0dd-b2f7-401a-836d-6ec3d4ff4b6e

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Theorems.hex_0b.hex_da.Thm_GlobalTheory_CompanionTheory_CechSerre_pi_H_bij
import Theorems.hex_25.hex_70.Thm_GlobalTheory_CompanionTheory_CechSerre_tup_bij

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
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R]
variable {C : Type u} [Category.{v} C] {ι : Type}
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α)) (F : C ⥤ ModuleCat.{w} R) (p q : ℕ) :
    Function.Bijective ((colCmp U hU F q).f p) :=
  pi_H_bij (fun i : Fin (p + 1) → ι => CH.cx ((capT U i).ι ⋙ F)) (fun i => (tupM U hU F i).hom)
    (fun q => tup_bij U hU F p q) q
end GlobalTheory.CompanionTheory.CechSerre
