-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.isCsdGL_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:45:36.30147+00:00
-- url     : https://prove2.me/submissions/bba7a0e2-c984-4af3-9ae7-8572a1e65ff3

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnitaryBC
variable (E : Type) [Field E] [NumberField E] [IsCMField E] {a : ℕ}
variable {E} {n : ℕ}
namespace GlobalTheory.UnitaryBC
theorem _root_.solution : IsCsdGL (Submodule.span ℂ {oneFn E a}) := by
  refine ⟨.refl _ _, fun o φ ψ h => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 φ.2
  change ψ.1 = act o φ.1
  rw [h, ← hc, map_smul, map_smul, act_oneFn, act_oneFn]
  cases o <;> rfl
end GlobalTheory.UnitaryBC
