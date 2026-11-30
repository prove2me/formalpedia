-- Prove2me | solution 1 for GlobalTheory.WeilM.SiegelModel.mem_schFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:35.515135+00:00
-- url     : https://prove2.me/submissions/d20281ff-b36b-4db4-84d4-32affde94523

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel
namespace GlobalTheory.WeilM.SiegelModel
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V → ℂ} :
    φ ∈ schFun V ↔ ∃ f : SchwartzMap V ℂ, (f : V → ℂ) = φ := by
  refine ⟨fun h => ?_, fun ⟨f, hf⟩ => Submodule.subset_span ⟨f, hf⟩⟩
  refine Submodule.span_induction (p := fun φ _ => ∃ f : SchwartzMap V ℂ, (f : V → ℂ) = φ) (fun _ h => h) ⟨0, rfl⟩ ?_ ?_ h
  · rintro _ _ _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f + g, rfl⟩
  · rintro a _ _ ⟨f, rfl⟩; exact ⟨a • f, rfl⟩
end GlobalTheory.WeilM.SiegelModel
