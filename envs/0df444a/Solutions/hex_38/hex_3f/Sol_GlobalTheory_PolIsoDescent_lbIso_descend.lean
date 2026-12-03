-- Prove2me | solution 1 for GlobalTheory.PolIsoDescent.lbIso_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:53.685808+00:00
-- url     : https://prove2.me/submissions/52eddaec-cd05-4993-b548-39544d928ea2

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_37.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfSmoothOfGeometricPoints
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_bc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoExtendOfNormalBase
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_1f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfRigidifiedFaithfullyFlatDescent
import Definitions.hex_56.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsPullbackOfFpqcLeft
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_3f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedAVIsoDescendsOfRationalThreeTorsion
import Theorems.hex_11.hex_25.Thm_GlobalTheory_PolIsoDescent_flat_surjective
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_bc.hex_3f.Thm_GlobalTheory_IsoExtend_exists_gen_of_chart
import Theorems.hex_46.hex_f8.Thm_GlobalTheory_IsoExtend_lbIso_pull_iff_gen
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_1a.hex_df.Thm_GlobalTheory_WeilCube_exists_gen_of_chart
import Theorems.hex_e2.hex_44.Thm_GlobalTheory_exists_gen_of_rigidified_of_flat_baseChange
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.PolIsoDescent
open GlobalTheory.GenSpread
namespace GlobalTheory.PolIsoDescent
theorem _root_.solution (hG : GlobalFnsSt) {K C : Type} [Field K] [Field C] (κ : Sp C ⟶ Sp K) (X : Over (Sp K))
    [GrpObj X] (hX : IsAbelianScheme X) {L M : LB X.left} (hL : L.IsLB) (hM : M.IsLB)
    (h : LBIso (L.pull (pullback.fst X.hom κ)) (M.pull (pullback.fst X.hom κ))) : LBIso L M := by
  obtain ⟨h₁, h₂⟩ := flat_surjective κ
  have hN := LB.isLB_div hM hL
  have : Subsingleton (Sp K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨i, hi⟩ := exists_chart hN (eSec X (default : PrimeSpectrum K))
  exact exists_gen_of_rigidified_of_flat_baseChange hG _ _ κ X _ hX hN h₁ h₂ inferInstance
    (IsoExtend.exists_gen_of_chart hN _ i fun y => by
      rw [Subsingleton.elim (α := Sp K) y (default : PrimeSpectrum K)]; exact hi)
    ((IsoExtend.lbIso_pull_iff_gen L M _).1 h)
end GlobalTheory.PolIsoDescent
