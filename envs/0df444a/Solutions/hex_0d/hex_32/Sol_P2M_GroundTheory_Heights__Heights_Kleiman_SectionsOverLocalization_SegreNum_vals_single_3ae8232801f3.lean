-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_single_3ae8232801f3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:05:48.337134+00:00
-- url     : https://prove2.me/submissions/1b6fdf76-e051-4648-9d8c-f687be182231

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Theorems.hex_08.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eq_zero_of_weight_5a0ad38cf8b9
import Theorems.hex_df.hex_24.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_peel_6cfeec2f25b4
import Theorems.hex_8c.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_vals_eq_span_7b6571a5e0c4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
variable {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
theorem _root_.solution (y : (Σ k, ι k) → Ω) (k : K) :
    vals F y (Pi.single k 1) = Submodule.span F (Set.range fun i => y ⟨k, i⟩) := by
  rw [vals_eq_span]
  congr 1
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, a', rfl, ha'⟩ := peel (d := 0) (by rw [ha, zero_add])
    rw [eq_zero_of_weight ha', zero_add]
    exact ⟨i, (aeval_X y _).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Finsupp.single ⟨k, i⟩ 1, by rw [Finsupp.weight_single, one_smul]; rfl, aeval_X y _⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
