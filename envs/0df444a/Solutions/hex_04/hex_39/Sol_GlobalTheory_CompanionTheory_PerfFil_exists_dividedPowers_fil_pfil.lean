-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfFil.exists_dividedPowers_fil_pfil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:55:35.024299+00:00
-- url     : https://prove2.me/submissions/1962709c-b9bd-4e42-a15b-96354e19e9cf

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_b3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerQuotientExists
import Definitions.hex_b5.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationMultiplicativeStatement
import Definitions.hex_fb.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationDividedPowerStructuresStatement
import Definitions.hex_43.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDividedPowersOnReductions
import Theorems.hex_04.hex_c7.Thm_GlobalTheory_CompanionTheory_PerfFil_exists_dividedPowers_map_mkAcr
import Theorems.hex_6c.hex_08.Thm_GlobalTheory_T_crystalline_filtration_multiplicative
import Theorems.hex_d4.hex_00.Thm_GlobalTheory_T_filtration_divided_power_structures


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfFil
namespace GlobalTheory.CompanionTheory.PerfFil
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ),
    (∃ δ : DividedPowers (A.Fil n 1), R.IsPd (A.mkAcr n) (A.Fil0 1) δ) ∧
      ∃ δ : DividedPowers (A.PFil n), R.IsPd (A.mkAcr n) A.PFil0 δ := by
  intro l _ A n
  obtain ⟨-, -, -, -, h1, h2, -⟩ := GlobalTheory.T.crystalline_filtration_multiplicative A
  obtain ⟨p1, p2, -⟩ := GlobalTheory.T.filtration_divided_power_structures A
  exact ⟨exists_dividedPowers_map_mkAcr A n _ p1 _ (h1 n 1),
    exists_dividedPowers_map_mkAcr A n _ p2 _ (h2 n)⟩
end GlobalTheory.CompanionTheory.PerfFil
