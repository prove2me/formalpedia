-- Prove2me | solution 1 for GlobalTheory.DiscSpec.Model.eq_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:17:08.44883+00:00
-- url     : https://prove2.me/submissions/c526a83d-b2ae-4227-8089-b5dab1a443b7

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
import Definitions.hex_aa.hex_fb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsDiscreteOfIsNormalised_4239c47e35479b35
import Theorems.hex_e9.hex_dc.Thm_GlobalTheory_CuspRep_RankOne_exists_eq_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host MeasureTheory Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.IdeleCovolume
open GlobalTheory GlobalTheory.DiscSpec GlobalTheory.DiscSpec.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.DiscSpec.Model
theorem _root_.solution {π π' : CuspSub E 1} (h : π.Iso π') : π = π' := by
  obtain ⟨χ, rfl⟩ := RankOne.exists_eq_twist π
  obtain ⟨χ', rfl⟩ := RankOne.exists_eq_twist π'
  rw [CG.ofChar_injective (Quotient.sound h)]
end GlobalTheory.DiscSpec.Model
