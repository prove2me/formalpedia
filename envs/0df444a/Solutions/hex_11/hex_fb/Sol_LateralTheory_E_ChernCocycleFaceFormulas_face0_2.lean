-- Prove2me | solution 2 for LateralTheory.E.ChernCocycleFaceFormulas.face0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:48.098128+00:00
-- url     : https://prove2.me/submissions/b6b610d2-0726-4d8b-a5c0-8a7fe5400edf

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_31.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleFaceFormulas
theorem solution {E : Spc} {U : Scheme.{0}} (x : Sx E 2 U) : x.face 0 = x.sub 1 1 (by omega) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
