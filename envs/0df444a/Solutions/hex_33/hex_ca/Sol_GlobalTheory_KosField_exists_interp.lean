-- Prove2me | solution 1 for GlobalTheory.KosField.exists_interp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:49:48.263054+00:00
-- url     : https://prove2.me/submissions/64c6547b-62f2-4d2a-b4e4-f45e2c3f9694

import Mathlib
import Definitions.hex_25.hex_02.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemSpanOfForallGermMemSpan
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsMaximalOfFinitePrimes
import Definitions.hex_3a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulExactOfRegular
import Definitions.hex_d9.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CubeCutRegularSequence
import Definitions.hex_75.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RingKrullDimLocalizationQuotientLe
import Definitions.hex_32.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLeNatCastNeZero
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_8c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulSectionsExactAlgClosedPolarisedAV
import Theorems.hex_15.hex_51.Thm_GlobalTheory_KosField_gs_germ
import Theorems.hex_8e.hex_6c.Thm_GlobalTheory_KosField_gs_co_change
import Theorems.hex_ef.hex_ff.Thm_GlobalTheory_KosField_zI_le
import Theorems.hex_f6.hex_9d.Thm_GlobalTheory_KosField_zI_eq
import Theorems.hex_aa.hex_fb.Thm_GlobalTheory_KosField_mem_basicOpen_iff
import Theorems.hex_72.hex_ed.Thm_GlobalTheory_KosField_gs_ch
import Theorems.hex_e2.hex_7c.Thm_GlobalTheory_GermInterp_exists_germ_sub_mem
import Theorems.hex_92.hex_66.Thm_GlobalTheory_ProjFrac_mem_basicOpen_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open GlobalTheory
noncomputable section
open GlobalTheory GlobalTheory.KosField
variable {X : Scheme.{0}} {L : LB X} {n l l' : ℤ} {V W : X.Opens}
variable {R : Type} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) {κ : Type} (D : κ → X.Opens)
namespace GlobalTheory.KosField
theorem _root_.solution {K : Type} [Field K] (p : X ⟶ Sp K) (hp : LocallyOfFiniteType p)
    (hL : L.IsLB) (hV : IsAffineOpen V) {k : L.ι} (h : V ≤ L.U k) {J : Type}
    (s : J → LB.Sec (pw L n)) (hZ : Set.Finite {y : X | ∀ i, y ∉ Out.nonzeroLocus (s i)})
    (c : X → L.ι) (hc : ∀ y, y ∈ L.U (c y)) (a : ∀ y : X, X.presheaf.stalk y) (l : ℤ) :
    ∃ σ : SecOn (pw L l) V, ∀ y : X, y ∈ V → (∀ i, y ∉ Out.nonzeroLocus (s i)) →
      gs (𝟙 X) y (V ⊓ L.U (c y)) (co σ (c y)) - a y ∈ zI s y (c y) := by
  obtain ⟨r, hr⟩ := GlobalTheory.GermInterp.exists_germ_sub_mem K X p V J (fun i => rs X h (sf (s i) k))
    (fun y => gs (𝟙 X) y (L.U (c y) ⊓ L.U k) ((L.g (c y) k ^ l)⁻¹).val * a y) hp hV
    (hZ.subset fun y hy i hi => hy.2 i ((mem_basicOpen_iff (s i) y h hy.1).2 hi))
  refine ⟨(ch hL l k h).symm r, fun y hy hz => ?_⟩
  have h1 := hr y hy fun i hi => hz i ((mem_basicOpen_iff (s i) y h hy).1 hi)
  have hO : y ∈ L.U (c y) ⊓ L.U k := ⟨hc y, h hy⟩
  rw [zI_eq s y h hy] at h1
  have h2 := Ideal.mul_mem_left _ (gs (𝟙 X) y (L.U (c y) ⊓ L.U k) (L.g (c y) k ^ l).val)
    (zI_le s y (h hy) (hc y) h1)
  rw [mul_sub, ← _root_.mul_assoc, ← gs_mul _ y _ hO, Units.mul_inv, gs_germ y hO 1, map_one, _root_.one_mul] at h2
  rwa [gs_co_change _ y hy (hc y) (h hy), ← gs_ch hL h _ y hy, LinearEquiv.apply_symm_apply]
end GlobalTheory.KosField
