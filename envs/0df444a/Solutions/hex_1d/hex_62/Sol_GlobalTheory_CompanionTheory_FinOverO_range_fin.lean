-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinOverO.range_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:47:16.957722+00:00
-- url     : https://prove2.me/submissions/2562aeb3-0209-44a7-8cab-4bed11e93870

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinatesStatement
import Definitions.hex_58.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGoodStatement
import Definitions.hex_c5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstantStatement
import Definitions.hex_14.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationPropertyStatement
import Definitions.hex_47.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijectiveStatement
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_d9.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModulesSerreClassStatement
import Definitions.hex_d6.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StableFamilyPropertiesStatement
import Definitions.hex_94.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapOAffine
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_CompanionTheory_FinOverO_sub_CH
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_CompanionTheory_FinOverO_sq_sub
import Theorems.hex_b5.hex_8c.Thm_GlobalTheory_CompanionTheory_FinOverO_sq_exact
import Theorems.hex_7f.hex_4d.Thm_GlobalTheory_CompanionTheory_FinOverO_gr_range
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_43.hex_69.Thm_GlobalTheory_T_finite_modules_serre_class
import Theorems.hex_db.hex_c2.Thm_GlobalTheory_T_sheaf_filtration_property
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinOverO
variable {O : Type} [CommRing O]
namespace GlobalTheory.CompanionTheory.FinOverO
theorem _root_.solution [IsNoetherianRing O] (hLoc : KH.LocGr) (hPoly : KH.PolyTf) (hSer : KH.GlobSerreSt) (hCech : KH.GrCechFin)
    (l s : ℕ) (hb : TFBase (dividedPowersBot O) l s) {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) [IsProper q]
    (U : Cov q) (n : ℕ) (r r' : ℤ) (hn : r' = r + n) (hs : r' ≤ s) (j : ℕ) :
    Module.Finite O (HQ (TO q l s (Set.range U.U)) r r' j) := by
  obtain ⟨𝒮, h𝒮⟩ := GlobalTheory.T.finite_modules_serre_class O
  have hF := GlobalTheory.T.sheaf_filtration_property (TO q l s (Set.range U.U))
  induction n generalizing r with
  | zero =>
    have e : r' = r := by simpa using hn
    subst e
    exact (h𝒮 _).1 (𝒮.zero _ (sub_CH _ (sq_sub _ _ fun T => le_rfl) j))
  | succ n ih =>
    have h1 := ih (r + 1) (by rw [hn]; push_cast; ring)
    have h3 := gr_range hLoc hPoly hSer hCech l s hb q U r (by push_cast at hn; omega) j
    exact (h𝒮 _).1 (𝒮.mid _ _ _ _ _ (sq_exact (sFil _ r) (sFil _ (r + 1)) (sFil _ r')
      (fun T => hF.anti (by push_cast at hn; omega) T) (fun T => hF.anti (by omega) T) j) ((h𝒮 _).2 h1) ((h𝒮 _).2 h3))
end GlobalTheory.CompanionTheory.FinOverO
