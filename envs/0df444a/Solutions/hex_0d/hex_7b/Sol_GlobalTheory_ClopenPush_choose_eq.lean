-- Prove2me | solution 1 for GlobalTheory.ClopenPush.choose_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:45:08.717411+00:00
-- url     : https://prove2.me/submissions/df06edab-aecf-4582-af3b-6e9c0aebc72b

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSecOfNot
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
open Set Topology
open ReciprocityTheory.AnForm.M (LocPot)
open GlobalTheory GlobalTheory.ClopenPush
open scoped Classical
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (u : Y → X)
variable {u}
omit [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.ClopenPush
theorem _root_.solution (hi : Function.Injective u) {y : Y} (h : u y ∈ range u) : h.choose = y :=
  hi h.choose_spec
end GlobalTheory.ClopenPush
