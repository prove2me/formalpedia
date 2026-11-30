-- Prove2me | solution 1 for GlobalTheory.AmpPull.basis_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:28:46.773972+00:00
-- url     : https://prove2.me/submissions/10a88ee4-4786-4bab-b786-5da277122986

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
import Theorems.hex_8a.hex_95.Thm_GlobalTheory_AmpPull_kap_fst
import Theorems.hex_c3.hex_42.Thm_GlobalTheory_AmpPull_kap_snd
import Theorems.hex_50.hex_02.Thm_GlobalTheory_AmpPull_kap_sq
import Theorems.hex_ba.hex_54.Thm_GlobalTheory_AmpPull_exists_kap_inv
import Theorems.hex_38.hex_e6.Thm_GlobalTheory_AmpPull_exists_rel_up
import Theorems.hex_22.hex_68.Thm_GlobalTheory_AmpPull_lin_down
import Theorems.hex_69.hex_3b.Thm_GlobalTheory_AmpPull_lin_up
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution (hP : IsPullback φ G'.hom G.hom f) (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) {N n : ℕ}
    {T' : Over Z'} {T : Over Z} {e : T'.left ⟶ T.left} (he : e ≫ T.hom = T'.hom ≫ f) {Y : Scheme.{0}} (χ : Y ⟶ T'.left)
    {b : Fin n → LB.Sec (LPow G L (N : ℤ) T)} {b'} (Rb : ∀ i, Rel w (kap hP.w T' T e he) (b i) (b' i))
    (H : BasisAlong G L N (Over.homMk (χ ≫ e) rfl : Over.mk ((χ ≫ e) ≫ T.hom) ⟶ T) b) :
    BasisAlong G' L' N (Over.homMk χ rfl : Over.mk (χ ≫ T'.hom) ⟶ T') b' := by
  intro s'
  have h₁ : 𝟙 Y ≫ (χ ≫ e) ≫ T.hom = (χ ≫ T'.hom) ≫ f := by rw [Category.id_comp, Category.assoc, he, Category.assoc]
  obtain ⟨κ', k₁, k₂⟩ := exists_kap_inv hP _ _ h₁
  obtain ⟨s, R⟩ := exists_rel_up hw hL hL' _ (kap_snd _ _ _ _ _) κ' k₁ k₂ s'
  have hs := kap_sq hP.w (T₁' := Over.mk (χ ≫ T'.hom)) (T₁ := Over.mk ((χ ≫ e) ≫ T.hom)) (e₁ := 𝟙 Y) h₁ he
    (Over.homMk χ rfl) (Over.homMk (χ ≫ e) rfl) (Category.id_comp _).symm
  obtain ⟨c, hc, hu⟩ := H s
  exact ⟨c, lin_down hL hs (kap_fst _ _ _ _ _) R Rb hc, fun c' hc' =>
    hu c' (lin_up hL' hs (kap_fst _ _ _ _ _) k₁ R Rb hc')⟩
end GlobalTheory.AmpPull
