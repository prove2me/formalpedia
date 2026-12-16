-- Prove2me | solution 1 for GlobalTheory.LatJet.An.Chain.iteratedFDeriv_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:42:47.963967+00:00
-- url     : https://prove2.me/submissions/d17ed637-1c58-4f28-b822-bd63ed575e0a

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivCompCongr
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical Topology ContDiff
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An GlobalTheory.LatJet.An.Chain
variable {I : Type} [Fintype I]
namespace GlobalTheory.LatJet.An.Chain
theorem _root_.solution {f : (I → ℂ) → I → ℂ} (hf : ContDiffAt ℂ ω f 0) (k : ℕ) (i : I)
    (m : Fin k → I → ℂ) : iteratedFDeriv ℂ k (fun z => f z i) 0 m = iteratedFDeriv ℂ k f 0 m i := by
  have h := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i).iteratedFDeriv_comp_left hf
    (i := k) le_top
  exact congrArg (fun L => L m) h
end GlobalTheory.LatJet.An.Chain
