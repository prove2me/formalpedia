-- Prove2me | solution 1 for GlobalTheory.GoodIdemTie.idemTie_of_tameTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:20:40.594834+00:00
-- url     : https://prove2.me/submissions/d60de001-53de-4d97-8943-92491d5b4a81

import Mathlib
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_15.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEqMapDomain
import Theorems.hex_ac.hex_e3.Thm_GlobalTheory_DimPartsCompare_TameTie_idemTie
import Theorems.hex_c5.hex_83.Thm_GlobalTheory_Published_GreenCuspidal_green


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.GoodIdemTie
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
namespace GlobalTheory.GoodIdemTie
theorem _root_.solution (hG : GlobalTheory.Published.GreenCuspidal) (D : D7) (om : ∀ i : Fin 2, (ZMod (D.host.g i))ˣ →* ℂˣ)
    (hT : GlobalTheory.DimPartsCompare.TameTie D om) : GlobalTheory.DimPartsCompare.IdemTie D om :=
  hT.idemTie hG.green
end GlobalTheory.GoodIdemTie
