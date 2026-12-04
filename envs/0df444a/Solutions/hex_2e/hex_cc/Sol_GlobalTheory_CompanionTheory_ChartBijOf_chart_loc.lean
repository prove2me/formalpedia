-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBijOf.chart_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:04:36.629651+00:00
-- url     : https://prove2.me/submissions/7c0538d1-879c-4934-8ada-d099ab28d3ca

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
import Theorems.hex_38.hex_e0.Thm_GlobalTheory_CompanionTheory_ChartBijOf_chart_isLocalization_away_alt
import Theorems.hex_8d.hex_6a.Thm_GlobalTheory_CompanionTheory_ChartBijOf_inf_eq_basicOpen
import Theorems.hex_71.hex_3f.Thm_GlobalTheory_CompanionTheory_ChartBijOf_inf_le_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z} {d : ℕ} {V : Z.Opens}
namespace GlobalTheory.CompanionTheory.ChartBijOf
theorem _root_.solution (c : BChart q i π d V) (S : Finset (Fin d)) (k : Fin d) (hk : k ∈ S) :
    letI : Algebra (Sec (π ≫ q) (({k} : Finset (Fin d)).inf c.C)) (Sec (π ≫ q) (S.inf c.C)) :=
      (secRes (π ≫ q) (Finset.inf_mono (Finset.singleton_subset_iff.2 hk))).toRingHom.toAlgebra
    IsLocalization.Away (R := Sec (π ≫ q) (({k} : Finset (Fin d)).inf c.C))
      (∏ j ∈ S, rs (inf_le_C c (Finset.mem_singleton_self k)) (c.u k j)) (Sec (π ≫ q) (S.inf c.C)) :=
  chart_isLocalization_away_alt c S k _ _ Finset.inf_singleton (inf_eq_basicOpen c hk) _ _
end GlobalTheory.CompanionTheory.ChartBijOf
