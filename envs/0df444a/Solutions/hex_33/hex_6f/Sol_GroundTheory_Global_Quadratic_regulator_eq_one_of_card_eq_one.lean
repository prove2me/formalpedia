-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.regulator_eq_one_of_card_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:05.835571+00:00
-- url     : https://prove2.me/submissions/c63b6ec4-784b-4be1-ae88-bde0016ab82d

import Mathlib
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology Complex NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution {F : Type*} [Field F] [NumberField F]
    (h : nrRealPlaces F + nrComplexPlaces F = 1) : regulator F = 1 := by
  have hcard : Fintype.card (InfinitePlace F) = 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, h]
  have hrank : rank F = 0 := by
    rw [rank, hcard]
  classical
  have : IsEmpty (Fin (rank F)) := by
    rw [hrank]
    infer_instance
  have : IsEmpty {w : InfinitePlace F // w ≠ dirichletUnitTheorem.w₀} :=
    ⟨fun w ↦ w.2 (Fintype.card_le_one_iff.1 hcard.le _ _)⟩
  rw [regulator_eq_det', Matrix.det_isEmpty, abs_one]
end GroundTheory.Global.Quadratic
