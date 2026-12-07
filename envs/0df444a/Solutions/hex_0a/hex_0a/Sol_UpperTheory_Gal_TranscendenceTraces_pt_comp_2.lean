-- Prove2me | solution 2 for UpperTheory.Gal.TranscendenceTraces.pt_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:12:23.383065+00:00
-- url     : https://prove2.me/submissions/dae666a8-645a-47a9-bd15-ca48a903a7e9

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_c6.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_WtDegConst
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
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
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TranscendenceTraces
theorem solution {Ω : Type} [Field Ω] {X Y : Scheme.{0}} (x : gp Ω ⟶ X) (f : X ⟶ Y) : pt (x ≫ f) = f (pt x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
