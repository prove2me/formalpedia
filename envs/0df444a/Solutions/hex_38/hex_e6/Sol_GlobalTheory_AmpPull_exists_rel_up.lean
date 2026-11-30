-- Prove2me | solution 1 for GlobalTheory.AmpPull.exists_rel_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:43:39.811318+00:00
-- url     : https://prove2.me/submissions/a4241c34-b53c-4181-a27f-079adac3f5ad

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_3b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AmpleDeterminantFramesPullbackOfIsAffineHom
import Theorems.hex_a6.hex_09.Thm_GlobalTheory_ArcPull_exists_up_sec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpPull
open GlobalTheory.LN GlobalTheory.ArcPull
variable {Z Z' : Scheme.{0}} {G : Over Z} {G' : Over Z'} {L : LB G.left} {L' : LB G'.left} {f : Z' ⟶ Z}
  {φ : G'.left ⟶ G.left}
variable {w : LB.Iso L' (L.pull φ)}
namespace GlobalTheory.AmpPull
theorem _root_.solution (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) {N : ℕ} {T' : Over Z'} {T : Over Z}
    (κ : (T' ⊗ G').left ⟶ (T ⊗ G).left) (hκ : κ ≫ (snd T G).left = (snd T' G').left ≫ φ)
    (κ' : (T ⊗ G).left ⟶ (T' ⊗ G').left) (h₁ : κ' ≫ κ = 𝟙 _) (h₂ : κ ≫ κ' = 𝟙 _)
    (s' : LB.Sec (LPow G' L' (N : ℤ) T')) : ∃ s, Rel w κ s s' := by
  obtain ⟨a, ha⟩ := exists_up_sec hw hL hL' (fun _ : Fin 1 => (snd T' G').left) (fun _ => (snd T G).left)
    (fun _ => (N : ℤ)) κ' (fun _ => by rw [Category.assoc, ← hκ, ← Category.assoc, h₁, Category.id_comp]) s'
  refine ⟨a, fun Y r y J J' hJ hJ' => ?_⟩
  have := ha Y (r ≫ κ) y J J' hJ hJ'
  rw [Fin.prod_univ_one, Category.assoc r κ κ', h₂, Category.comp_id] at this
  exact this
end GlobalTheory.AmpPull
