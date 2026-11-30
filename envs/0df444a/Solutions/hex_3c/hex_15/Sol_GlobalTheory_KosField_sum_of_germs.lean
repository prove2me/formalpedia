-- Prove2me | solution 1 for GlobalTheory.KosField.sum_of_germs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:43:35.668049+00:00
-- url     : https://prove2.me/submissions/46a1e766-5298-4851-8096-e297fdf1395e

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
import Theorems.hex_7d.hex_d0.Thm_GlobalTheory_KosField_sum_mulPw_iff
import Theorems.hex_8e.hex_6c.Thm_GlobalTheory_KosField_gs_co_change
import Theorems.hex_ef.hex_ff.Thm_GlobalTheory_KosField_zI_le
import Theorems.hex_f6.hex_9d.Thm_GlobalTheory_KosField_zI_eq
import Theorems.hex_aa.hex_fb.Thm_GlobalTheory_KosField_mem_basicOpen_iff
import Theorems.hex_72.hex_ed.Thm_GlobalTheory_KosField_gs_ch
import Theorems.hex_92.hex_66.Thm_GlobalTheory_ProjFrac_mem_basicOpen_iff
import Theorems.hex_cc.hex_7a.Thm_GlobalTheory_mem_span_of_forall_germ_mem_span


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
theorem _root_.solution (hL : L.IsLB) (hV : IsAffineOpen V) {k : L.ι} (h : V ≤ L.U k) {g : ℕ}
    (s : Fin g → LB.Sec (pw L n)) (e : l' = l + n) (c : X → L.ι) (hc : ∀ y, y ∈ L.U (c y))
    (σ : SecOn (pw L l') V)
    (hσ : ∀ y : X, y ∈ V → (∀ i, y ∉ Out.nonzeroLocus (s i)) →
      gs (𝟙 X) y (V ⊓ L.U (c y)) (co σ (c y)) ∈ zI s y (c y)) :
    ∃ t : Fin g → SecOn (pw L l) V,
      σ = ∑ j ∈ Finset.univ.filter (fun j : Fin g => (j : ℕ) < g), mulPw (s j) l l' V (t j) := by
  rw [sum_mulPw_iff hL k h _ s e, Finset.filter_true_of_mem (fun j _ => j.2)]
  have := GlobalTheory.mem_span_of_forall_germ_mem_span X V (Fin g) (fun i => rs X h (sf (s i) k)) (ch hL l' k h σ) hV fun y hy hz => by
    rw [zI_eq s y h hy, gs_ch hL h σ y hy, gs_co_change σ y hy (h hy) (hc y)]
    exact Ideal.mul_mem_left _ _ (zI_le s y (hc y) (h hy)
      (hσ y hy fun i hi => hz i ((mem_basicOpen_iff (s i) y h hy).2 hi)))
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1 this
  exact ⟨r, by rw [← hr]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _⟩
end GlobalTheory.KosField
