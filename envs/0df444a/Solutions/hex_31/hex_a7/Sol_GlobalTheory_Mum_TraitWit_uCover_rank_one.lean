-- Prove2me | solution 1 for GlobalTheory.Mum.TraitWit.uCover_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:33.065952+00:00
-- url     : https://prove2.me/submissions/76a72d24-34b6-45a7-b195-a845cd944eab

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Theorems.hex_0b.hex_a5.Thm_GlobalTheory_Mum_TraitWit_exists_uCover
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_5c.hex_ab.Thm_GlobalTheory_Mum_base_powerSeries
import Theorems.hex_9c.hex_2e.Thm_GlobalTheory_TateUnif_exists_unif_rank_one
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum
attribute [instance] UCover.grp UCover.comm
attribute [instance] Secs.grp
open GlobalTheory.Mum.TraitWit
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
namespace GlobalTheory.Mum.TraitWit
theorem _root_.solution : ∃ (C : UCover (PowerSeries ℚ)) (D : DegData (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ)))
    (G : Over (Sp (PowerSeries ℚ))) (_ : GrpObj G) (_ : IsCommMonObj G), C.A.g = 1 ∧ C.G.left = G.left ∧
      Module.finrank ℤ D.toPre.X = 1 ∧ Nonempty (Unif (maximalIdeal _) D C.A G) := by
  obtain ⟨A, G, _, _, D, U, hG, hA, hr, -⟩ := GlobalTheory.TateUnif.exists_unif_rank_one
  obtain ⟨C, -, rfl, h⟩ := exists_uCover ⟨inferInstance, base_powerSeries.1.2.2.2, base_powerSeries.2⟩ hG U
  exact ⟨C, D, G, _, _, hA, h, hr, ⟨U⟩⟩
end GlobalTheory.Mum.TraitWit
