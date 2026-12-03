-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_flat_chart_structureMap_764670b3f799
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:39:50.973546+00:00
-- url     : https://prove2.me/submissions/f064140a-3603-4763-a84d-d947f4b055a9

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_ae.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PPNFlat
import Theorems.hex_be.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_chart_structureMap_eq_65cf4ab6fd24

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory GroundTheory.Arith.SchemeCoh MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS
theorem _root_.solution (A : Type u) [CommRing A] (N : ℕ) (j : Fin (N + 1)) :
    ((HomogeneousLocalization.fromZeroRingHom (ProjSpace.grading A N)
        (Submonoid.powers (X j : MvPolynomial (Fin (N + 1)) A))).comp
        (algebraMap A (ProjSpace.grading A N 0))).Flat := by
  rw [chart_structureMap_eq]
  refine RingHom.Flat.comp ?_ (RingHom.Flat.of_bijective (ProjSpace.chartEquiv A j).symm.bijective)
  rw [← MvPolynomial.algebraMap_eq, RingHom.flat_algebraMap_iff]
  infer_instance
end GroundTheory.Heights₂.Heights.SectionsLatticeFS
