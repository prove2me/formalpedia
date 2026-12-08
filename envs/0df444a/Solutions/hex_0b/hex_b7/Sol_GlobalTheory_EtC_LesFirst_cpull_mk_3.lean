-- Prove2me | solution 3 for GlobalTheory.EtC.LesFirst.cpull_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:57:37.241992+00:00
-- url     : https://prove2.me/submissions/accdfb7d-5b69-46cd-973f-62ee5955a819

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_64.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainShortExactOfInjectiveTerms
import Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyLongExactFirstOfInjective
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LesFirst
variable {R : Type} [CommRing R]
theorem solution {K L I : Cx R} (φ : K ⟶ L) {n : ℤ} (z : Cocycle L I n) :
    cpull φ I n (CohomologyClass.mk z) = CohomologyClass.mk (zcomp (Cocycle.ofHom φ) z (zero_add n)) := by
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
  | (try unfold cpull; try unfold CohomologyClass.mk; try unfold zcomp; first | rfl | omega | ring | norm_num | simp_all | grind)
