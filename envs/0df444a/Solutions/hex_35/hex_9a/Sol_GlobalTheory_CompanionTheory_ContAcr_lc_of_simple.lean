-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContAcr.lc_of_simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:11:23.401217+00:00
-- url     : https://prove2.me/submissions/ffdee64e-17de-4224-8726-5a80b495880b

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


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
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace
variable {R B X : Type} [CommRing R] [CommRing B] [TopologicalSpace X]
variable {j : B →+* R} {ev : X → R →+* B} {E : Clopens X → R}
namespace GlobalTheory.CompanionTheory.ContAcr
theorem _root_.solution (hj : ∀ z b, ev z (j b) = b) (h1 : ∀ z (V : Clopens X), z ∈ V → ev z (E V) = 1) {x : R}
    (hx : Simple j ev E x) : IsLocallyConstant fun z => ev z x := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun z => ?_
  obtain ⟨V, hz, h⟩ := hx z
  refine ⟨V, V.isOpen, hz, fun z' hz' => ?_⟩
  have := congrArg (ev z') h
  rwa [map_mul, map_mul, h1 z' V hz', hj, one_mul, one_mul] at this
end GlobalTheory.CompanionTheory.ContAcr
