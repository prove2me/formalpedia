-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedInEx.lam0_dpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:56:30.011276+00:00
-- url     : https://prove2.me/submissions/2150b8a7-8b95-4011-be27-f4eeb530475d

import Mathlib
import Definitions.hex_d0.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapAcrFromBase
import Definitions.hex_3c.hex_bd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GalOCOkToOC
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_af.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_JEqPdPow
import Definitions.hex_76.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowersOnFiltration
import Theorems.hex_9f.hex_40.Thm_GlobalTheory_CompanionTheory_RedInEx_eq_of_fact_mul
import Theorems.hex_6e.hex_54.Thm_GlobalTheory_CompanionTheory_RedInEx_lam0_mem_of_mem_fil0_one
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedInEx
open PAlg
variable {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A]
variable {I : Ideal A} {γ : DividedPowers I} {s : ℕ}
namespace GlobalTheory.CompanionTheory.RedInEx
theorem _root_.solution (hb : TFBase γ l s) (lam : Acris l →+* A)
    (hξ : lam (algebraMap (Ainf l) (Acris l) (xi0 l)) ∈ I) {x z : (base l).Acr0} (hx : x ∈ (base l).Fil0 1) (k : ℕ)
    (hz : (k.factorial : (base l).Acr0) * z = x ^ k) : lam0 lam z = γ.dpow k (lam0 lam x) := by
  refine eq_of_fact_mul hb k ?_
  rw [γ.factorial_mul_dpow_eq_pow (lam0_mem_of_mem_fil0_one hb lam hξ hx), ← map_natCast (lam0 lam), ← map_mul, hz, map_pow]
end GlobalTheory.CompanionTheory.RedInEx
