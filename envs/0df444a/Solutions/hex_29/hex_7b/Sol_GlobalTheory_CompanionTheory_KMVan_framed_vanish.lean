-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KMVan.framed_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:18:21.136769+00:00
-- url     : https://prove2.me/submissions/4d057344-aed7-4230-a6cb-8f4205660b16

import Mathlib
import Definitions.hex_74.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BaseCompat
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_c1.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToH0BijectiveOfInitial
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
import Definitions.hex_61.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomology
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_03.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothCoordinateCover
import Definitions.hex_9f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpen
import Definitions.hex_9b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrame
import Definitions.hex_9d.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeUniversal
import Definitions.hex_db.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeExpansion
import Definitions.hex_30.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeFiltrationQuotient
import Definitions.hex_c8.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeTorsionFree
import Definitions.hex_e3.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdSomeZero
import Definitions.hex_e8.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOfBasicOpenTop
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_17.hex_16.Thm_CrystallineSemistableComparison_P_adj
import Theorems.hex_d7.hex_57.Thm_CrystallineSemistableComparison_P_initial
import Theorems.hex_23.hex_0b.Thm_CrystallineSemistableComparison_P_les
import Theorems.hex_63.hex_65.Thm_CrystallineSemistableComparison_P_ses_cochains
import Theorems.hex_31.hex_85.Thm_GlobalTheory_CompanionTheory_LocGr_H_succ_subsingleton
import Theorems.hex_53.hex_71.Thm_GlobalTheory_T_filtration_critical_comparison_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.B CrystallineSemistableComparison.Pb DividedPowers CompanionTheory.KM.G4 GlobalTheory.CompanionTheory.KMGys ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.KMGys.Trace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KMVan
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.KMVan
theorem _root_.solution : ∀ (d : ℕ) {C : Type 1} [Category.{0} C] {Φ : PDF R C} (Q : Poly Φ)
    (hQ : Q.Crit (fun _ => IdF.bot _) 0) (E : Frame Φ d) (n : ℕ), d < n →
    Subsingleton (CH.H (sq (IdF.top Φ.A) (IdF.bot Φ.A)) n)
  | 0, C, _, Φ, Q, hQ, E, n, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact GlobalTheory.CompanionTheory.LocGr.H_succ_subsingleton _ E.initial m
  | d + 1, C, _, Φ, Q, hQ, E, n, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hT : ∀ r, Q.Crit (fun _ => IdF.top Φ.A) r := fun r T b => ⟨fun _ _ => trivial, fun _ => trivial⟩
    have hB : ∀ r, Q.Crit (fun _ => IdF.bot Φ.A) r := fun r T b => hQ T b
    obtain ⟨β, b1, b2, b3, -⟩ := GlobalTheory.T.filtration_critical_comparison_map Q E (fun _ => IdF.top Φ.A) (fun _ => IdF.bot Φ.A) 0
      (fun _ T x _ => trivial) (hT _) (hT _) (hB _) (hB _)
    obtain ⟨i1, i2, i3⟩ := CrystallineSemistableComparison.P.ses_cochains _ β b1 b2 b3
    obtain ⟨δ, -, -, e1, -, e3⟩ := CrystallineSemistableComparison.P.les _ _ i1 i2 i3
    have hC : ∀ j, d < j → Subsingleton (CH.H (Cut.P0 Q ⋙ Cut.U E ⋙ sq (IdF.top Φ.A) (IdF.bot Φ.A)) j) := fun j hj => by
      haveI h0 : Subsingleton (CH.H (Cut.U E ⋙ sq (IdF.top Φ.A) (IdF.bot Φ.A)) j) :=
        solution d (Cut.Q1 Q) (fun Y b => hQ Y.T b) (Cut.E1 E) j hj
      exact (CrystallineSemistableComparison.P.adj (Cut.U E ⋙ sq (IdF.top Φ.A) (IdF.bot Φ.A)) (Cut.P0 Q) (Cut.inc E) (Cut.adj Q) j).2.subsingleton
    have hP : Subsingleton (CH.H (Pt.U E ⋙ sq (IdF.top Φ.A) (IdF.bot Φ.A)) (m + 1)) := by
      refine ⟨fun x y => ?_⟩
      have key : ∀ z : CH.H (Pt.U E ⋙ sq (IdF.top Φ.A) (IdF.bot Φ.A)) (m + 1), z = 0 := fun z => by
        haveI := hC (m + 1) (by omega)
        haveI := hC m (by omega)
        obtain ⟨w, rfl⟩ := (e3 m z).1 (Subsingleton.elim _ _)
        rw [Subsingleton.elim w 0, map_zero]
      rw [key x, key y]
    exact (CrystallineSemistableComparison.P.adj (sq (IdF.top Φ.A) (IdF.bot Φ.A)) (Pt.U E) (Pt.S E) (Pt.adj E) (m + 1)).1.subsingleton
end GlobalTheory.CompanionTheory.KMVan
