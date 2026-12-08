-- Prove2me | solution 3 for GroundTheory.Global.mem_finiteInvDifferent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:03:27.587086+00:00
-- url     : https://prove2.me/submissions/3c5aba26-8fbe-4b16-bc4d-7a9d4048ed7e

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
theorem solution {a : FiniteAdeleRing (𝓞 K) K} :
    a ∈ finiteInvDifferent K ↔ ∀ v : HeightOneSpectrum (𝓞 K), a v ∈ localInvDifferent v := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold HeightOneSpectrum; try unfold localInvDifferent; first | tauto | simp_all | grind | aesop)
