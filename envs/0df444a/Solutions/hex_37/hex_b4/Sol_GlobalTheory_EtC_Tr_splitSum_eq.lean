-- Prove2me | solution 1 for GlobalTheory.EtC.Tr.splitSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:29.827109+00:00
-- url     : https://prove2.me/submissions/cb379fad-e3b3-40e2-a35a-49992a8376d2

import Mathlib
import Definitions.hex_72.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoveringOfForallMem
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomExtOfCoveringStatement
import Definitions.hex_5f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingSieveMemEtaleTopologyStatement
import Definitions.hex_81.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitByBaseChangeStatement
import Definitions.hex_17.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomGlueOfCoveringStatement
import Definitions.hex_e7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeSheafSumSectionsEqOfTwoSplittingsStatement
import Definitions.hex_be.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueIsTransfer
import Theorems.hex_24.hex_bf.Thm_GlobalTheory_T_freeSheaf_sum_sections_eq_of_two_splittings


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
variable (R : Type) [CommRing R]
namespace GlobalTheory.EtC.Tr
theorem _root_.solution {Z X V : Scheme.{0}} {f : Z ⟶ X} {y : V ⟶ X} (h : Splits f y) {m : ℕ} {s : Fin m → (V ⟶ Z)}
    (hs : SplitBy f y s) : splitSum R f y h = ∑ j, (free R).map (yoneda.map (s j)) :=
  GlobalTheory.T.freeSheaf_sum_sections_eq_of_two_splittings R h.choose_spec.choose_spec hs
end GlobalTheory.EtC.Tr
