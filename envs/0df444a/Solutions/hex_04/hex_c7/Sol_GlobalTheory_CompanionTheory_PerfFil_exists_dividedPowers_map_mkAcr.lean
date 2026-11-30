-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfFil.exists_dividedPowers_map_mkAcr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:35:11.707635+00:00
-- url     : https://prove2.me/submissions/dccdb880-fc5c-41b1-b0e7-174a0bcafd1b

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_b3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerQuotientExists
import Definitions.hex_b5.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationMultiplicativeStatement
import Definitions.hex_fb.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationDividedPowerStructuresStatement
import Definitions.hex_43.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDividedPowersOnReductions
import Theorems.hex_2a.hex_06.Thm_GlobalTheory_CompanionTheory_PerfFil_mem_span_pow_of_factorial_mul_eq
import Theorems.hex_8f.hex_7b.Thm_CrystallineSemistableComparison_PAlg_acris_torsion_free
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_CompanionTheory_PdTF_exists_dividedPowers_map_quotient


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
theorem _root_.solution {l : ℕ} [hl : Fact l.Prime] (A : PAlg l) (n : ℕ)
    (I : Ideal A.Acr0) (hI : R.PdI I) (K : Ideal (A.Acr n)) (hK : K = I.map (A.mkAcr n)) :
    ∃ δ : DividedPowers K, R.IsPd (A.mkAcr n) I δ := by
  subst hK
  exact GlobalTheory.CompanionTheory.PdTF.exists_dividedPowers_map_quotient A.acris_torsion_free I
    (Ideal.span {(l : A.Acr0) ^ n}) hI
    fun x _ hx k hk y e => mem_span_pow_of_factorial_mul_eq A.acris_torsion_free hl.out n hx hk e
end GlobalTheory.CompanionTheory.PerfFil
