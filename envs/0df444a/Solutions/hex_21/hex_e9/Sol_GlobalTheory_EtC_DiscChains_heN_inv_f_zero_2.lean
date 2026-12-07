-- Prove2me | solution 2 for GlobalTheory.EtC.DiscChains.heN_inv_f_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:03.627036+00:00
-- url     : https://prove2.me/submissions/2471bc70-4ec3-44da-957e-7f995fa9c833

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_7a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsBasic
import Definitions.hex_a4.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNaturalHomotopyEquivChainsConstantPresheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.DiscChains
variable (R : Type) [CommRing R]
theorem solution (P : PSh) :
    (heN R P).inv.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).hom := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
