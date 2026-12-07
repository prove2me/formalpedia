-- Prove2me | solution 2 for WeilConjectures.Etale.specMap_algebraMap_eq_specAlgebraMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:01.07776+00:00
-- url     : https://prove2.me/submissions/b7690bed-5002-4eb7-9a04-c8fe2b6edb71

import Mathlib
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_20.hex_a7.Def_WeilConjectures_Etale_KcNatHyp

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
theorem solution (K : Type) [Field K] :
    Spec.map (CommRingCat.ofHom (algebraMap K K)) = specAlgebraMap K K := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
