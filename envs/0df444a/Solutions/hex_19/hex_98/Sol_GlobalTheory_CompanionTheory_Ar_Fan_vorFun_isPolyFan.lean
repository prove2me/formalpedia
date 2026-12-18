-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fan.vorFun_isPolyFan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T22:52:33.748173+00:00
-- url     : https://prove2.me/submissions/74338cba-f3de-451b-91a9-d380f3a0ddb7

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_ec.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VorFunHomogSuperadd
import Definitions.hex_de.hex_38.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeFinitelyManyOrbitsStatement
import Definitions.hex_d5.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VoronoiFunctionIntegralPositiveStatement
import Definitions.hex_4d.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VoronoiFanIsPolyhedral
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_c4.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Fan_vorFun_homog_superadd
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_f8.hex_76.Thm_GlobalTheory_T_psd_cone_finitely_many_orbits
import Theorems.hex_6b.hex_b3.Thm_GlobalTheory_T_voronoi_function_integral_positive
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan
namespace GlobalTheory.CompanionTheory.Ar.Fan
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (g q : ℕ),
    (∀ (Y : Type) [AddCommGroup Y] [Module O Y] [Module.Finite O Y] [Module.Projective O Y], HasRedCover bar Y) →
    Module.finrank ℤ O * q ≤ g → IsPolyFan bar q (vorFun O g) := by
  intro O _ _ _ _ bar g q hred hg X _ _ _ _ hX
  obtain ⟨hhom, hsup⟩ := vorFun_homog_superadd O bar g X
  obtain ⟨hint, hpos⟩ := GlobalTheory.T.voronoi_function_integral_positive O bar g q X hg hX
  exact
    { homog := hhom
      superadd := hsup
      integral := fun β _ h => hint β h
      pos := fun β hβ h h0 => hpos β hβ.1 h h0
      finite := GlobalTheory.T.psd_cone_finitely_many_orbits O bar g hred X }
end GlobalTheory.CompanionTheory.Ar.Fan
