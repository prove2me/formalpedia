-- Prove2me | solution 1 for LateralTheory.Q.SSteinT.Rel.refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:43:34.626397+00:00
-- url     : https://prove2.me/submissions/d3a29c19-95a7-4fe5-93d9-b8ddcbc923e2

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_6f.hex_fb.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SSteinTPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain FractionalIdeal Matrix
open scoped nonZeroDivisors
open LateralTheory LateralTheory.Q LateralTheory.Q.SSteinT
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
variable {J : Type} [Fintype J] [DecidableEq J]
namespace LateralTheory.Q.SSteinT
namespace Rel
theorem _root_.solution (𝔞 : J → HeightOneSpectrum R →₀ ℤ) : Rel 𝔞 𝔞 (1 : K) :=
  ⟨1, det_one, fun x => by rw [one_mulVec]⟩
end Rel
end LateralTheory.Q.SSteinT
