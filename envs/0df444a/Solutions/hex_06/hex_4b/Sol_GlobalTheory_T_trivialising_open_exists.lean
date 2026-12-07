-- Prove2me | solution 1 for GlobalTheory.T.trivialising_open_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:03:54.054038+00:00
-- url     : https://prove2.me/submissions/eb473d98-ae94-41fc-8c82-c6c3eb32504d

import Mathlib
import Definitions.hex_52.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialisingOpenExists
import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialisingOpenExistsStatement
import Theorems.hex_58.hex_d5.Thm_GlobalTheory_WeilIntegral_hasTrivialisingOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDivGroup GlobalTheory.WeilIntegral GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel TensorProduct CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChTor CategoryTheory.MonObj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] (Λ : Type) [CommRing Λ] [StarRing Λ] (P : Point p v O Λ), SpecialFibreNotInClosure p O → HasTrivialisingOpen P := by
  first | exact @GlobalTheory.WeilIntegral.hasTrivialisingOpen | exact GlobalTheory.WeilIntegral.hasTrivialisingOpen | (intros; apply GlobalTheory.WeilIntegral.hasTrivialisingOpen <;> assumption)
end _root_.GlobalTheory.T
