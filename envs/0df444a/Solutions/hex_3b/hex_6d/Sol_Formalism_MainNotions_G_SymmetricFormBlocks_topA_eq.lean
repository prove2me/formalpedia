-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.topA_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T21:38:58.326052+00:00
-- url     : https://prove2.me/submissions/a8d66780-41e4-4b73-93f2-ccbaa5733619

import Definitions.hex_e4.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LettersExt
import Definitions.hex_56.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DimYOvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)

set_option maxHeartbeats 400000 in
theorem solution (dl : DCl X) (l : Fin X.s) : topA C0 CE1 CE2 X dl l = (Wl C0 CE1 CE2 X dl l).sup id := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [C0, DCl, Wl, dl, id, sup, topA]; done)
  | (simp [C0, DCl, Wl, dl, id, sup, topA] <;> ring)
  | (unfold C0 DCl Wl dl id sup topA <;> simp)
  | (simp only [C0, DCl, Wl, dl, id, sup, topA] <;> rfl)
