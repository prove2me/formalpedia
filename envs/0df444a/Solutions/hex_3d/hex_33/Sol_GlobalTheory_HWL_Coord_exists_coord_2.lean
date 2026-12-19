-- Prove2me | solution 2 for GlobalTheory.HWL.Coord.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T06:34:36.334043+00:00
-- url     : https://prove2.me/submissions/e4af8939-346d-4685-813f-84752a1757e8

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Theorems.hex_7b.hex_7c.Thm_GlobalTheory_HWL_Coord_Lg_mul
import Theorems.hex_82.hex_f6.Thm_GlobalTheory_HWL_Coord_continuous_Lg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Coord
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.HWL.Coord
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] (χ : G →* ℤ_[l]ˣ) (hχ : Continuous χ)
    (g₀ : G) (h0 : large₂ (χ g₀) ≠ 0) (hle : ∀ g, ‖large₂ (χ g)‖ ≤ ‖large₂ (χ g₀)‖) :
    ∃ lam : G →* Multiplicative ℤ_[l], Continuous lam ∧ (∀ g, lam g = 1 ↔ large₂ (χ g) = 0) ∧
      ∀ g, lam g = Multiplicative.ofAdd 1 ↔ large₂ (χ g) = large₂ (χ g₀) := by
  let f : G → ℤ_[l] := fun g => ⟨large₂ (χ g) / large₂ (χ g₀), by
    rw [norm_div]; exact div_le_one_of_le₀ (hle g) (norm_nonneg _)⟩
  have hf : Continuous f := ((continuous_Lg.comp hχ).div_const _).subtype_mk _
  refine ⟨MonoidHom.mk' (fun g => Multiplicative.ofAdd (f g)) fun a b => ?_,
    continuous_ofAdd.comp hf, fun g => ?_, fun g => ?_⟩
  · rw [← ofAdd_add]
    refine congrArg _ (Subtype.ext ?_)
    change large₂ (χ (a * b)) / large₂ (χ g₀) = large₂ (χ a) / large₂ (χ g₀) + large₂ (χ b) / large₂ (χ g₀)
    rw [map_mul, Lg_mul, add_div]
  · rw [MonoidHom.mk'_apply, ofAdd_eq_one]
    refine Subtype.ext_iff.trans ?_
    change large₂ (χ g) / large₂ (χ g₀) = 0 ↔ _
    rw [div_eq_zero_iff, or_iff_left h0]
  · rw [MonoidHom.mk'_apply, Multiplicative.ofAdd.apply_eq_iff_eq]
    refine Subtype.ext_iff.trans ?_
    change large₂ (χ g) / large₂ (χ g₀) = 1 ↔ _
    rw [div_eq_one_iff_eq h0]
end GlobalTheory.HWL.Coord
