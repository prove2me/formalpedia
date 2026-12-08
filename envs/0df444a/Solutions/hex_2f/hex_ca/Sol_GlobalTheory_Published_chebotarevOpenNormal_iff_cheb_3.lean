-- Prove2me | solution 3 for GlobalTheory.Published.chebotarevOpenNormal_iff_cheb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:42.356579+00:00
-- url     : https://prove2.me/submissions/54ba37a5-a2c0-4337-9b76-85f323dbc1c0

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_73.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevOpenNormalIffDegreeOne_e5bb70bc307b329d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published
theorem solution : ChebotarevOpenNormal ↔ GlobalTheory.TwSys.Cheb := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold ChebotarevOpenNormal; try unfold GlobalTheory.TwSys.Cheb; first | tauto | simp_all | grind | aesop)
