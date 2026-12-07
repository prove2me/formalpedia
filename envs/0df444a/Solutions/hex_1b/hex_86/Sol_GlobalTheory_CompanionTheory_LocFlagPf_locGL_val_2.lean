-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LocFlagPf.locGL_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:50:55.935488+00:00
-- url     : https://prove2.me/submissions/ae3dae83-2ed4-4d1b-8367-6d801902665d

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution (v : InfinitePlace E) (d : GL (Fin n) E) :
    (PositivityTheory.Rg.BcB.D4.locGL v d).val = d.val.map v.embedding := by 
  rfl
