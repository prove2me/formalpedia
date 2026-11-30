-- Prove2me | solution 1 for GlobalTheory.LvT.LocF.incf_ker_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:50:51.17639+00:00
-- url     : https://prove2.me/submissions/52e679da-c911-4f22-8765-6a02b414f1bd

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Theorems.hex_ac.hex_3a.Thm_GlobalTheory_LvT_LocF_incf_ext
import Theorems.hex_f1.hex_02.Thm_GlobalTheory_LvT_LocF_latticeFunctionalPair_mem_eq_of_ker_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open GlobalTheory.LvT.LocF
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.LocF
theorem _root_.solution (p p' : PP Lc n) (hk : p.ker = p'.ker) {e : Fin n → Lc.K} (he : p.1.f e = 1)
    (he' : p'.1.f e = 1) : p = p' :=
  incf_ext p p' (fun x => ⟨fun h => (latticeFunctionalPair_mem_eq_of_ker_eq p p' hk he he' x h).1,
    fun h => (latticeFunctionalPair_mem_eq_of_ker_eq p' p hk.symm he' he x h).1⟩) fun x h => (latticeFunctionalPair_mem_eq_of_ker_eq p p' hk he he' x h).2
end GlobalTheory.LvT.LocF
