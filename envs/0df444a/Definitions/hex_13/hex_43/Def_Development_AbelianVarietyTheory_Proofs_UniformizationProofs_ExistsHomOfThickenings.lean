-- Prove2me | Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:19:39.815509+00:00
-- url     : https://prove2.me/theorems/1343f1d4-b5f9-5d63-a6ce-62f26fc77124
-- title:
--   Exists Hom Of Thickenings
-- statement:
--   Definitions and structural lemmas for Exists Hom Of Thickenings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsHomOfThickenings.lean

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_7e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPull
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_ef.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomEqOfPullSections
import Definitions.hex_d3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsProjectiveAlgebraisationFormalEmbeddingStatement
import Definitions.hex_5c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsIsoOfIsClosedImmersion
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.MorAlg
variable {X X' X'' : Scheme.{0}} {κ : Type}
def Carries (φ : X' ⟶ X) {H : LB X} {H' : LB X'} (w : LB.Iso H' (H.pull φ)) (s : κ → LB.Sec H)
    (s' : κ → LB.Sec H') : Prop :=
  ∀ j z (k : H.ι) (k' : H'.ι), φ z ∈ H.U k → z ∈ H'.U k' →
    gs φ z _ ((s j).f k) = (Geo.Tor.gw w (𝟙 _) z k k').val * gs (𝟙 _) z _ ((s' j).f k')
theorem gs_stalk (r : X'' ⟶ X') (q : X' ⟶ X) (z : X'') (W : X.Opens) (h : q (r z) ∈ W)
    (a : Γ(X, W)) : (r.stalkMap z).hom (gs q (r z) W a) = gs (r ≫ q) z W a := by
  rw [gs_eq q (r z) W h, gs_eq (r ≫ q) z W h]
  exact Scheme.Hom.germ_stalkMap_apply r (q ⁻¹ᵁ W) z h _
theorem Carries.at {φ : X' ⟶ X} {H : LB X} {H' : LB X'} {w : LB.Iso H' (H.pull φ)} {s : κ → LB.Sec H}
    {s' : κ → LB.Sec H'} (h : Carries φ w s s') (r : X'' ⟶ X') (j : κ) (z : X'') (k : H.ι) (k' : H'.ι)
    (hk : φ (r z) ∈ H.U k) (hk' : r z ∈ H'.U k') :
    gs (r ≫ φ) z _ ((s j).f k) = (Geo.Tor.gw w r z k k').val * gs r z _ ((s' j).f k') := by
  have hm : r z ∈ (H.pull φ).U (fun _ => k) ⊓ H'.U k' := ⟨mem_pull.2 hk, hk'⟩
  have e := congrArg (r.stalkMap z).hom (h j (r z) k k' hk hk')
  have g : ∀ a, (r.stalkMap z).hom (gm (𝟙 X') (r z) ((H.pull φ).U (fun _ => k) ⊓ H'.U k') a).val =
      (gm r z _ a).val := fun a => by
    rw [← gs_unit (𝟙 X') (r z) _ hm, gs_stalk r (𝟙 X') z _ hm, Category.comp_id, gs_unit r z _ hm]
  rw [gs_stalk r φ z _ hk, map_mul, gs_stalk r (𝟙 X') z _ hk', Category.comp_id] at e
  refine e.trans (congrArg (· * _) ?_)
  exact g _
def IsPull (φ : X' ⟶ X) {H : LB X} {H' : LB X'} (s : κ → LB.Sec H) (s' : κ → LB.Sec H') : Prop :=
  ∃ w : LB.Iso H' (H.pull φ), w.IsGen ∧ Carries φ w s s'
variable {F : X' ⟶ X} {F' : X'' ⟶ X'} {H : LB X} {H' : LB X'} {H'' : LB X''} {s : κ → LB.Sec H}
  {s' : κ → LB.Sec H'} {s'' : κ → LB.Sec H''}
theorem IsPull.comp (hH : H.IsLB) (hH' : H'.IsLB) (hH'' : H''.IsLB) (a : IsPull F s s') (b : IsPull F' s' s'') :
    IsPull (F' ≫ F) s s'' := by
  obtain ⟨w, hw, c⟩ := a
  obtain ⟨w', hw', c'⟩ := b
  rw [isGen_iff] at hw hw'
  obtain ⟨w'', T⟩ := exists_comp hH' w w' hw hw' hH hH''
  refine ⟨w'', (isGen_iff _).2 (T.pgen_comp hH' hw hw'), fun j z k k'' hk hk'' => ?_⟩
  obtain ⟨i, hi⟩ := exists_chart hH' (F' z)
  rw [c.at F' j z k i hk hi, c' j z i k'' hi hk'', T _ (𝟙 _) z k i k'' hk hi hk'', Category.id_comp,
    Units.val_mul, _root_.mul_assoc]
end GlobalTheory.MorAlg


