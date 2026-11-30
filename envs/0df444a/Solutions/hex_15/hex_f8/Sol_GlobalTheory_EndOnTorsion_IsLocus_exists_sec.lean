-- Prove2me | solution 1 for GlobalTheory.EndOnTorsion.IsLocus.exists_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:21:36.644319+00:00
-- url     : https://prove2.me/submissions/1de6bdce-2b88-474f-8613-ee800e1949e3

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_of_lbIso
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EndOnTorsion
open CechPic LBGerm TorsionZero
variable {X Y : Scheme.{0}}
namespace GlobalTheory.EndOnTorsion
namespace IsLocus
theorem _root_.solution {L : LB X} (hL : L.IsLB) {W : X.Opens} (h : IsLocus (cls L hL) W) :
    ∃ s : L.Sec, nonzeroLocus s = W := by
  obtain ⟨L', hL', s', e, rfl⟩ := h
  exact exists_sec_nonzeroLocus_eq_of_lbIso hL hL' ((cls_eq_iff _ _).1 e.symm) s'
end IsLocus
end GlobalTheory.EndOnTorsion
