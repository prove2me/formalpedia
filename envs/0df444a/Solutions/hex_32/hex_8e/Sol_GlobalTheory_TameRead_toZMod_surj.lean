-- Prove2me | solution 1 for GlobalTheory.TameRead.toZMod_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:57:30.851862+00:00
-- url     : https://prove2.me/submissions/ff77c499-6558-4e30-9808-7b1176ea7e76

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_0b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselWittDecomposition
import Definitions.hex_0c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTameInflationCharacterOfPadicIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys ValuativeRel Filter Topology
open GlobalTheory GlobalTheory.TameRead
namespace GlobalTheory.TameRead
theorem _root_.solution (g : ℕ) [Fact g.Prime] : Function.Surjective (PadicInt.toZMod (p := g)) := by
  intro a
  refine ⟨(a.val : ℤ_[g]), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]
end GlobalTheory.TameRead
