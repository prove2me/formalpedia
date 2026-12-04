-- Prove2me | solution 1 for GlobalTheory.DiscSpec.Model.exists_discrete_speh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:21.624963+00:00
-- url     : https://prove2.me/submissions/e0bf68f0-9bdf-4882-be8c-13d0b04e11cc

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
import Definitions.hex_aa.hex_fb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsDiscreteOfIsNormalised_4239c47e35479b35
import Theorems.hex_28.hex_bb.Thm_GlobalTheory_DiscSpec_Model_isDiscrete_of_isNormalised
import Theorems.hex_de.hex_d0.Thm_GlobalTheory_DiscSpec_isNormalised_triv
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_DiscSpec_isSpehOf_one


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
theorem _root_.solution : ∃ (V : Submodule ℂ (Sm E 1)) (π : CuspSub E 1),
    IsDiscrete V ∧ IsNormalised π ∧ IsSpehOf V π 1 :=
  ⟨_, _, isDiscrete_of_isNormalised (isNormalised_triv le_rfl), isNormalised_triv le_rfl, isSpehOf_one _⟩
end GlobalTheory.DiscSpec.Model
