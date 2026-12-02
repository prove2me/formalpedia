-- Prove2me | solution 1 for GlobalTheory.OTY.TwEst.extendByZeroOnSubset_apply_coe
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:51:20.472287+00:00
-- url     : https://prove2.me/submissions/76476027-6ff5-45c2-a8ab-1bc8b2c0002a

import Definitions.hex_8c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroOnSubsetApplyCoe
set_option autoImplicit false
open GlobalTheory.OTY.TwEst

theorem solution {Y : Type*} (U : Set Y) (f : U → ℂ) (y : U) : ext0 U f y = f y := by
  classical
  simp [ext0, y.property]
