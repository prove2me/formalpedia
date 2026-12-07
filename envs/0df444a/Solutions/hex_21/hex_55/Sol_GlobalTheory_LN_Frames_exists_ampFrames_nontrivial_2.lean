-- Prove2me | solution 2 for GlobalTheory.LN.Frames.exists_ampFrames_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:17:22.024916+00:00
-- url     : https://prove2.me/submissions/f5b53b8b-2cf9-4f55-b0e6-ea6ed088f088

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Theorems.hex_32.hex_af.Thm_GlobalTheory_LN_Frames_cDvr_padicInt
import Theorems.hex_2b.hex_eb.Thm_GlobalTheory_LN_Frames_nonempty_point_chart
import Theorems.hex_8d.hex_e3.Thm_GlobalTheory_LN_Frames_twistingSheaf_transition_ne_one
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_LN_Frames_ampFrames_constFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
open GlobalTheory.LN.Frames
variable {Z : Scheme.{0}} (G : Over Z) (A : LB Z) (N : ℕ)
namespace GlobalTheory.LN.Frames
theorem _root_.solution (p : ℕ) [Fact p.Prime] (C : _root_.WeierstrassCurve ℤ_[p]) :
    ∃ F : AmpFrames (constFamily C) ((ProjSpace.O1 ℤ_[p] 1).pull (constFamily C).hom) N,
      F.n = 1 ∧ F.r = -1 - N ∧ F.s = 1 ∧ (∃ i j, F.A.g i j ≠ 1) ∧ CDvr ℤ_[p] ∧
      ∀ i, ∃ χ : Sp ℤ_[p] ⟶ (F.A.U i).toScheme, Set.range (jK ℤ_[p] ≫ χ ≫ (F.A.U i).ι) ⊆ abLocus (constFamily C) := by
  obtain ⟨⟨F, hA, hn, hr, hs⟩, hab⟩ := ampFrames_constFamily N C
  refine ⟨F, hn, hr, hs, ?_, cDvr_padicInt p, ?_⟩
  · rw [hA]; exact ⟨_, _, twistingSheaf_transition_ne_one _⟩
  · rw [hA, hab]
    exact fun i => (nonempty_point_chart _ 1 i).elim fun χ => ⟨χ, Set.subset_univ _⟩
end GlobalTheory.LN.Frames
