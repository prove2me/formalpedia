-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_segre_diag_f25f00aca0b2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:44:50.634161+00:00
-- url     : https://prove2.me/submissions/a603f9b7-f7f3-4f7e-92a4-152db861c8d1

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Theorems.hex_4f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_3220b8bf4809
import Theorems.hex_df.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreBlock_le_cd8ae8a23300
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (joinVec joinChart oneBlock pullDeg locIn modelPts)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution [DecidableEq K] (d : ∀ k, ι k) (hd : segreVec y d ≠ 0)
    (p : Ideal (chartRingOver S (oneBlock (segreVec y)) (fun _ : Unit => d))) [p.IsPrime] :
    locIn (chartRingOver S (oneBlock (segreVec y)) (fun _ : Unit => d)) p =
      locIn (chartRingOver S (segreJoin y) (segreChart d d))
        (p.comap (Subalgebra.inclusion (segre_diag_le_block (S := S) y d hd))) := by
  have h1 := segreBlock_le (S := S) y d d
  have h2 := segre_diag_le_block (S := S) y d hd
  have e : (p.comap (Subalgebra.inclusion h2)).comap (Subalgebra.inclusion h1) = p := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_comap]
    rw [show Subalgebra.inclusion h2 (Subalgebra.inclusion h1 x) = x from Subtype.ext (by simp)]
  rw [locIn_eq_of_le _ _ h1 (p.comap (Subalgebra.inclusion h2)) ?_, e]
  intro r
  refine ⟨1, ?_, by simpa using h2 r.2⟩
  rw [map_one]
  exact (Ideal.ne_top_iff_one _).mp (Ideal.IsPrime.ne_top inferInstance)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
