-- Prove2me | Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:33:30.945485+00:00
-- url     : https://prove2.me/theorems/6b30ac47-c3eb-5653-bd02-054eb56d4afd
-- title:
--   Regular Group
-- statement:
--   Definitions and structural lemmas for Regular Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularGroup.lean

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_3a.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedSatake
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
noncomputable section
namespace GlobalTheory.CompanionTheory.PlaceBlocks
variable {K : Type} [Field K] [NumberField K]
def vOf (w : PlK K) : Pl :=
  ⟨w.asIdeal.under (𝓞 ℚ), inferInstance, Ideal.under_ne_bot (𝓞 ℚ) w.ne_bot⟩
theorem finite_over (v : Pl) : {w : PlK K | w.asIdeal.LiesOver v.asIdeal}.Finite := by
  have hf := IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)
  refine Set.Finite.of_finite_image (f := fun w : PlK K => w.asIdeal) (hf.subset ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.isPrime, hw⟩
  · intro w _ w' _ h
    exact HeightOneSpectrum.ext h
def fib (K : Type) [Field K] [NumberField K] (v : Pl) : Finset (PlK K) := (finite_over v).toFinset
end GlobalTheory.CompanionTheory.PlaceBlocks


