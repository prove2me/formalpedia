-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.TF.mem_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:51:54.725101+00:00
-- url     : https://prove2.me/submissions/92cb52ae-18ff-4790-bb4c-3c3cac235dc3

import Definitions.hex_5d.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestBlockForm
import Definitions.hex_7d.hex_52.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterWtAnti
import Definitions.hex_75.hex_d4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FormCoreSK
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_d5.hex_8e.Def_Formalism_PolynomialDimension_MultinomialDepth_FockGaussComparisonHolds
import Definitions.hex_1e.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FockRAddRight
import Theorems.hex_d2.hex_e2.Thm_Formalism_L2_G_Model_Lin_Pol
import Theorems.hex_4a.hex_e3.Thm_Formalism_L2_G_Model_Lin_comp
import Theorems.hex_de.hex_3e.Thm_Formalism_L2_G_Model_Lin_one
import Theorems.hex_14.hex_f2.Thm_Formalism_L2_G_Model_Th0_inj
import Theorems.hex_27.hex_f0.Thm_Formalism_L2_G_Model_map_Pol
import Theorems.hex_55.hex_06.Thm_Formalism_L2_G_Model_mem_Pol
import Theorems.hex_40.hex_25.Thm_Formalism_L2_G_Model_mem_tens_dw
import Theorems.hex_a5.hex_8e.Thm_Formalism_L2_G_Model_mem_tens_nabla


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.TF
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (Lin Th0 Aa Lin_comp Lin_one Lin_Pol Th0_inj mem_tens_nabla mem_tens_dw map_Pol mem_Pol VS)
open Formalism.L2.G.Model.TS
namespace Formalism.MainNotions.ColumnSystems.Pf.TF
theorem _root_.solution {O Kf X : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup X] [Module Kf X] [Module O X]
    [IsScalarTower O Kf X] {c : Kf} {M : Submodule O X} {x : X} : x ∈ scale c M ↔ ∃ y ∈ M, c • y = x := by
  unfold scale
  rw [Submodule.mem_map]
  rfl
end Formalism.MainNotions.ColumnSystems.Pf.TF
