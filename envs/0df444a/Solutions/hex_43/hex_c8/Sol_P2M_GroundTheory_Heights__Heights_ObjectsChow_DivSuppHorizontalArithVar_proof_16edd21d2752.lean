-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_DivSuppHorizontalArithVar_proof_16edd21d2752
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:03:28.486079+00:00
-- url     : https://prove2.me/submissions/87f95e7c-b504-4760-83c3-48941cc7925f

import Mathlib
import Definitions.hex_b3.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LinFormOneZero
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_6b.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PDivSuppHorizontalArithVar
import Theorems.hex_cb.hex_19.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_linForm_67474a920261
import Theorems.hex_98.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_Geo_dim_quot_minimal_add_one
import Theorems.hex_d1.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_of_mem_minimalPrimes
import Theorems.hex_69.hex_06.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_G_Geo_withBot_eq_of_add_one_58e311162724b416


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp Xc)
namespace GroundTheory.Heights₂.Heights.ObjectsChow
namespace DivSuppHorizontalArithVar
theorem _root_.solution : DivSuppHorizontalArithVar.Statement := by
  intro n d P u H hP hu hH hHor
  obtain ⟨hK, ⟨hPp, hPh, -⟩, -, hPdim⟩ := hP
  obtain ⟨hHmin, hHrel⟩ := hH
  have := hPp
  have h1 := ReciprocityTheory.ChartRestriction.G.Geo.dim_quot_minimal_add_one P H _ hu hHmin
  rw [hPdim] at h1
  refine ⟨hK, ⟨hHmin.1.1, ReciprocityTheory.ChartRestriction.G.Geo.isMultiHomogIdeal_of_mem_minimalPrimes hPh
    (isMultiHomog_linForm u) hHmin, hHrel⟩, hHor,
    ReciprocityTheory.ChartRestriction.G.Geo.withBot_eq_of_add_one ?_⟩
  rw [h1, show d + 1 + Fintype.card Unit = d + Fintype.card Unit + 1 by omega]
end DivSuppHorizontalArithVar
end GroundTheory.Heights₂.Heights.ObjectsChow
