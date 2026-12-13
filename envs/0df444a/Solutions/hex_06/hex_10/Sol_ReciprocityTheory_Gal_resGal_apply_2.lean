-- Prove2me | solution 2 for ReciprocityTheory.Gal.resGal_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:20.033485+00:00
-- url     : https://prove2.me/submissions/27a90fa2-4bf0-4b71-b3a8-87568195ecc3

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_71.hex_ac.Def_ReciprocityTheory_Hypotheses_Descent
import Definitions.hex_1a.hex_00.Def_ReciprocityTheory_GaloisValuations_GlobalEA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open ReciprocityTheory ReciprocityTheory.Gal
open Formalism.ConjugateSelfDual ReciprocityTheory.Hyp
variable {F L Ω : Type*} [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω] [Algebra L Ω]
  [IsScalarTower F L Ω]
theorem solution (σ : G L Ω) (x : Ω) : resGal F L Ω σ x = σ x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold resGal; first | rfl | simp_all | ring | omega | grind | aesop)
