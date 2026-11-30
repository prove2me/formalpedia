-- Prove2me | solution 1 for GlobalTheory.CoveringCompare.typings_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:47.749307+00:00
-- url     : https://prove2.me/submissions/69d25b20-1633-4ad0-95ee-67006d642cb8

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_29.hex_14.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CoveringAndSmoothness
import Definitions.hex_7f.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CoveringAbelianLocusSmooth
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_1c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoveringAndSmoothnessIffOfSeparableSplitting
import Theorems.hex_a5.hex_08.Thm_GlobalTheory_CoveringCompare_isChartAt_iff
import Theorems.hex_e7.hex_f6.Thm_GlobalTheory_CoveringCompare_covered_iff
import Theorems.hex_32.hex_91.Thm_GlobalTheory_CoveringCompare_abLocusSmooth_iff
import Theorems.hex_2f.hex_bb.Thm_GlobalTheory_CoveringCompare_splitFibres_iff_imperfect
import Theorems.hex_c2.hex_21.Thm_GlobalTheory_CoveringCompare_goodPrime_iff
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_CoveringCompare_smoothnessLemma_iff
import Theorems.hex_65.hex_f1.Thm_GlobalTheory_CoveringCompare_coveringLemma_iff_restricted
import Theorems.hex_7f.hex_29.Thm_GlobalTheory_CoveringCompare_coveringLemma_imp
import Theorems.hex_b1.hex_d4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CoveringAbelianLocusSmooth_goodPrime_iff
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
open GlobalTheory GlobalTheory.CoveringCompare
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.CoveringCompare
theorem _root_.solution :
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
      (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (p : ℕ),
      (∀ (x : Y.X) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (ξ : Sp R ⟶ Y.X),
        CoveringAbelianLocusSmooth.IsChartAt Y x R ξ ↔ UniformizationBase.IsUnifBase Y R ξ ∧ ξ (IsLocalRing.closedPoint R) = x) ∧
      ((∀ x, UniformizationBase.CovAt Y p x) ↔ CoveringAbelianLocusSmooth.CoveredByCharts Y p) ∧
      (UniformizationBase.AbLocusSmooth Y ↔ CoveringAbelianLocusSmooth.AbLocusSmooth Y) ∧ (UniformizationBase.GoodPrime l p ↔ CoveringAbelianLocusSmooth.GoodPrime l p) ∧
      (Y.SplitFibres ↔ ∀ x : Y.X, ¬ PerfectField (Y.X.residueField x) →
        ∃ (k : Type) (_ : Field k) (_ : Algebra (Y.X.residueField x) k),
          FiniteDimensional (Y.X.residueField x) k ∧ Algebra.IsSeparable (Y.X.residueField x) k ∧
            SplitOver Y.t.G x k)) ∧
    (UniformizationBase.SmoothnessLemma ↔ CoveringAbelianLocusSmooth.SmoothnessLemma) ∧
    (CoveringAbelianLocusSmooth.CoveringAndSmoothness ↔ CoveringForSplitFibres ∧ UniformizationBase.SmoothnessLemma) ∧
    (UniformizationBase.CoveringAndSmoothness → CoveringAbelianLocusSmooth.CoveringAndSmoothness) :=
  ⟨fun _ _ _ _ _ _ l _ _ _ _ _ Y p =>
      ⟨fun x R _ _ _ ξ => isChartAt_iff Y x R ξ, covered_iff Y p, abLocusSmooth_iff Y, goodPrime_iff l p,
        splitFibres_iff_imperfect Y⟩,
    smoothnessLemma_iff, and_congr coveringLemma_iff_restricted smoothnessLemma_iff.symm,
    fun h => ⟨coveringLemma_imp h.1, smoothnessLemma_iff.1 h.2⟩⟩
end GlobalTheory.CoveringCompare
