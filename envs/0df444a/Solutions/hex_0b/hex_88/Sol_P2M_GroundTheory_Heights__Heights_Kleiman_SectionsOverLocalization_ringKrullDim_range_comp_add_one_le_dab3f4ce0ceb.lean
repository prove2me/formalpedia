-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_range_comp_add_one_le_dab3f4ce0ceb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:18:51.502127+00:00
-- url     : https://prove2.me/submissions/eed50cd2-470e-493d-aed6-78b8c42a6515

import Mathlib
import Definitions.hex_a3.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastTail
import Definitions.hex_3a.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDegZeroLocalRing
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Theorems.hex_58.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_rangeCompMap_surjective_b7e7e9b85fb6
import Theorems.hex_80.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ringKrullDim_eq_of_relDim_2d6e7bcb477f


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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver mConeMapOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim ringKrullDim_eq_of_relDim)
noncomputable section
variable {F A T T' : Type*} [CommRing F] [CommRing A] [CommRing T] [CommRing T'] [Algebra F A] [Algebra F T]
  [Algebra F T']
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution [IsDomain T] (φ : A →ₐ[F] T) (ψ : T →ₐ[F] T') (a : A)
    (ha : φ a ≠ 0) (hψ : ψ (φ a) = 0) :
    ringKrullDim (ψ.comp φ).range + 1 ≤ ringKrullDim φ.range := by
  let r : φ.range := ⟨φ a, a, rfl⟩
  have hr : r ∈ nonZeroDivisors φ.range :=
    mem_nonZeroDivisors_of_ne_zero fun h => ha (congrArg Subtype.val h)
  let χ := (rangeCompMap φ ψ).toRingHom
  have hχr : ∀ b ∈ Ideal.span {r}, χ b = 0 := by
    intro b hb
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    rw [map_mul]
    have : χ r = 0 := Subtype.ext hψ
    rw [this, mul_zero]
  have h1 := ringKrullDim_le_of_surjective _
    (Ideal.Quotient.lift_surjective_of_surjective _ hχr (rangeCompMap_surjective φ ψ))
  exact (add_le_add h1 le_rfl).trans (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
