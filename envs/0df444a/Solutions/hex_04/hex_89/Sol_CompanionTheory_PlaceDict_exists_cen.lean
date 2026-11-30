-- Prove2me | solution 1 for CompanionTheory.PlaceDict.exists_cen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:44:30.965503+00:00
-- url     : https://prove2.me/submissions/e3dc1f15-9c9c-4050-b828-8818bf6525eb

import Mathlib
import Definitions.hex_e5.hex_a9.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_ExistsCen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise
noncomputable section
open CompanionTheory CompanionTheory.PlaceDict
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace CompanionTheory.PlaceDict
theorem _root_.solution (Q : Ideal (𝓞 Ω)) [hQ : Q.IsMaximal] : ∃ A : ValuationSubring Ω, cen A = Q := by
  obtain ⟨A, -, hA⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (integralClosure ℤ Ω).toSubring) Q hQ.ne_top
  exact ⟨A, (hQ.eq_of_le (cen_prime A).ne_top fun b hb => (A.mem_nonunits_iff).1 (hA ⟨b, hb, rfl⟩)).symm⟩
end CompanionTheory.PlaceDict
