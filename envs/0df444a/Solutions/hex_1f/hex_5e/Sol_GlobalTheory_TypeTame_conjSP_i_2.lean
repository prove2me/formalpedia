-- Prove2me | solution 2 for GlobalTheory.TypeTame.conjSP_i
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:00:21.109401+00:00
-- url     : https://prove2.me/submissions/bb342acf-ec2e-4181-8ff4-30f188f226f8

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_21.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjSPV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open GlobalTheory GlobalTheory.TypeTame
theorem solution {L : Type} [Field L] [NumberField L] [IsCMField L] (s : SplitPlace L) (x : L) :
    (conjSP s).i x = s.i (IsCMField.complexConj L x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
