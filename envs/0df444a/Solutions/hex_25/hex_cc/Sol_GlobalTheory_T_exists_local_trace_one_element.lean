-- Prove2me | solution 1 for GlobalTheory.T.exists_local_trace_one_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:28:09.14912+00:00
-- url     : https://prove2.me/submissions/8cfa2649-d292-4cf3-a168-04356dd35609

import Mathlib
import Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalTraceOneElement
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalTraceOneElementStatement
import Theorems.hex_7a.hex_e2.Thm_GlobalTheory_TamOne_exists_add_intLocConj_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), ∃ w : intLoc (maximalRealSubfield E) E v, w + intLocConj v w = 1 := by
  first | exact @GlobalTheory.TamOne.exists_add_intLocConj_eq_one | exact GlobalTheory.TamOne.exists_add_intLocConj_eq_one | (intros; apply GlobalTheory.TamOne.exists_add_intLocConj_eq_one <;> assumption)
end _root_.GlobalTheory.T
