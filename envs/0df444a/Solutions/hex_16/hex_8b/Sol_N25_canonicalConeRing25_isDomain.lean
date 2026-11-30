-- Prove2me | solution 1 for N25.canonicalConeRing25_isDomain
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:39:09.201393+00:00
-- url     : https://prove2.me/submissions/3ef90dd7-7ac1-4ecd-80c9-71f71d96bc82

import Mathlib
import Theorems.hex_e6.hex_bb.Thm_N25_canonicalConeRing25_isDomain_of_regular
import Definitions.hex_99.hex_e7.Def_N25_CanonicalProjectiveCharts
import Definitions.hex_d0.hex_62.Def_N25_CanonicalChartDehomogenization
import Definitions.hex_c7.hex_70.Def_N25_CanonicalProjectivePrincipalOpen
import Definitions.hex_b0.hex_09.Def_N25_UnitPlaneFieldPointLiftOverField
import Definitions.hex_bd.hex_16.Def_N25_CanonicalOpenChart
import Definitions.hex_c7.hex_cb.Def_N25_UnitPlaneAlgebraOverRing
import Definitions.hex_7f.hex_07.Def_N25_BirationalIdentities
import Definitions.hex_b7.hex_a3.Def_N25_CanonicalOpenAlgebraOverRing
import Definitions.hex_e5.hex_6a.Def_N25_CanonicalPrincipalOpenChart
import Definitions.hex_7e.hex_d5.Def_N25_CanonicalConePolynomial
import Theorems.hex_a4.hex_0c.Thm_N25_canonicalConeToTower25_coordinate
import Theorems.hex_94.hex_0d.Thm_N25_canonicalConeA25_isRegular
import Theorems.hex_c9.hex_68.Thm_N25_canonicalConeBoundaryMap25_A
import Definitions.hex_e0.hex_87.Def_N25_CanonicalConeTower
import Definitions.hex_2a.hex_47.Def_N25_CanonicalConeBoundary
import Definitions.hex_8d.hex_1d.Def_N25_CanonicalConeTowerEquiv
import Theorems.hex_a4.hex_30.Thm_N25_canonicalAChartRing25_isDomain
import Definitions.hex_0f.hex_3d.Def_N25_CanonicalAChartTower
import Theorems.hex_22.hex_b9.Thm_N25_canonicalAChartToTower25_coordinate
import Definitions.hex_61.hex_f0.Def_N25_CanonicalAChartTowerEquiv
import Mathlib.AlgebraicGeometry.Properties
import Definitions.hex_47.hex_5a.Def_N25_CanonicalProjectiveGenericPoint

/-! Reducedness and irreducibility of the literal Proj from its homogeneous cone. -/

noncomputable section

universe u

namespace N25

open AlgebraicGeometry HomogeneousLocalization

variable (K : Type u) [Field K]

/-- The full literal homogeneous cone is a domain over every coefficient field. -/
theorem _root_.solution : IsDomain (CanonicalConeRing25 K) := by
  letI := canonicalAChartRing25_isDomain K
  letI : IsDomain (CanonicalAProjRing25 K) :=
    Function.Injective.isDomain (canonicalAChartAlgEquiv25 K).symm.toRingHom
      (canonicalAChartAlgEquiv25 K).symm.injective
  exact canonicalConeRing25_isDomain_of_regular K (canonicalConeA25_isRegular K)

end N25
