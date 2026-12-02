-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_bound_of_chart_07a9104845d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:35:30.436817+00:00
-- url     : https://prove2.me/submissions/79a26531-57f3-480d-a065-6f1f808c9850

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_56.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PChartLatSection
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_91.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_MemChartRingZOfMemChartRing
import Theorems.hex_a8.hex_df.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_chart_mem_8ff22a87ada2
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_78.hex_50.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_evalCone_chartMonomial_ne_zero_504e49938418
import Theorems.hex_69.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_exists_chart_da5014d82c1f
import Theorems.hex_37.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_live_of_ne_76717d206e78
import Theorems.hex_d0.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_exists_chart_3cad6f9af78e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ chartLat)
open _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SmallSectionsEquivalence
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SmallSectionsEquivalence
theorem _root_.solution {P : ArithVariety n} {D : Heights.AddBlockData P} {d : ι → ℕ}
    {g : ((k : ι) → Fin (n k + 1)) → Fin (D.size + 1) → MvPolynomial (Coord n) ℤ}
    (h : D.IsFormSystem d g) {F : MvPolynomial (Fin (D.size + 1)) ℤ} {τ : ℕ}
    (hF : F.IsHomogeneous τ) (N : HermLine n)
    (hb : ∀ c, P.IsLive c → ∀ z ∈ P.points ℂ,
      ‖evalCone z (aeval (g c) F)‖ ≤ ‖evalCone z (chartMonomial c d ^ τ)‖ * N.metric z ^ τ)
    {p q : MvPolynomial (Coord n) ℤ} (hpq : P.mkF p = aeval D.elt F * P.mkF q) :
    ∀ z ∈ P.points ℂ, ‖evalCone z p‖ ≤ ‖evalCone z q‖ * N.metric z ^ τ := by
  intro z hz
  obtain ⟨c, hcz⟩ := SectionSmall.exists_chart hz
  have hc : P.IsLive c := SectionSmall.live_of_ne hz hcz
  have hm : evalCone z (chartMonomial c d ^ τ) ≠ 0 := by
    rw [← chartMonomial_nsmul]
    exact SectionSmall.evalCone_chartMonomial_ne_zero hcz _
  have h0 := hz.2 _ (chart_mem h hF hpq c hc)
  have he : evalCone z (chartMonomial c d ^ τ) * evalCone z p =
      evalCone z (aeval (g c) F) * evalCone z q := by
    simp only [evalCone, eval₂_sub, eval₂_mul] at h0 ⊢
    exact sub_eq_zero.mp h0
  have hle : ‖evalCone z (chartMonomial c d ^ τ)‖ * ‖evalCone z p‖ ≤
      ‖evalCone z (chartMonomial c d ^ τ)‖ * (‖evalCone z q‖ * N.metric z ^ τ) := by
    rw [← norm_mul, he, norm_mul]
    calc ‖evalCone z (aeval (g c) F)‖ * ‖evalCone z q‖
        ≤ ‖evalCone z (chartMonomial c d ^ τ)‖ * N.metric z ^ τ * ‖evalCone z q‖ :=
          mul_le_mul_of_nonneg_right (hb c hc z hz) (norm_nonneg _)
      _ = ‖evalCone z (chartMonomial c d ^ τ)‖ * (‖evalCone z q‖ * N.metric z ^ τ) := by ring
  exact le_of_mul_le_mul_left hle (norm_pos_iff.mpr hm)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SmallSectionsEquivalence
