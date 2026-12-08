-- Prove2me | solution 3 for GroundTheory.Automorphic.ArchWhittakerC.PW.mem_monoAlg_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:52:38.786572+00:00
-- url     : https://prove2.me/submissions/68582ade-d98f-4a16-91aa-24e7f10128f9

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.PW
open Matrix MeasureTheory Complex Finset Polynomial
variable (g : U2 → ℂ)
variable {g}
theorem solution {f : C(U2, ℂ)} : f ∈ monoAlg ↔ f ∈ Submodule.span ℂ monoSet := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold monoAlg; try unfold Submodule.span; try unfold monoSet; first | tauto | simp_all | grind | aesop)
