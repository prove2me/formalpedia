-- Prove2me | solution 2 for GlobalTheory.EtC.SchCls.map_units_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:07:47.617242+00:00
-- url     : https://prove2.me/submissions/9ec9f31f-99cc-43d7-bf94-936fe30609f6

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_64.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSec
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SchCls
variable {R : Type} [CommRing R]
theorem solution {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (u : ℤˣ) (y : Sec F U) :
    Sec.map φ (u • y) = u • Sec.map φ y := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Sec.map; first | rfl | omega | ring | norm_num | simp_all | grind)
