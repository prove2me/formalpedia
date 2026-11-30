-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.isDiscrete_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:08:34.190005+00:00
-- url     : https://prove2.me/submissions/c5ecdcad-e5ee-4d4e-a8d1-e198c91335dd

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3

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
theorem _root_.solution (h : ∀ c : ℂ, IsSqInt fun _ : GA E a => c * 1) :
    IsDiscrete (Submodule.span ℂ {oneFn E a}) :=
  ⟨fun _ => isAutForm_const, fun φ hφ => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hφ
      exact h c,
    isStable_const, fun e => oneFn_ne_zero (Submodule.span_singleton_eq_bot.1 e),
    fun W hW _ => (nonzero_span_atom _ oneFn_ne_zero).le_iff.1 hW⟩
end GlobalTheory.UnitaryBC
