-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AcrMod.uJ_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:45:04.869402+00:00
-- url     : https://prove2.me/submissions/6ecdff60-110f-4cee-9f90-61bbfddcd304

import Mathlib
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Theorems.hex_bf.hex_f4.Thm_GlobalTheory_CompanionTheory_AcrMod_factor_factor
import Theorems.hex_e4.hex_a9.Thm_CrystallineSemistableComparison_B_le_pfil
import Theorems.hex_f6.hex_06.Thm_CrystallineSemistableComparison_R_mem_jacobson_of_complete
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AcrMod
variable {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ)
namespace GlobalTheory.CompanionTheory.AcrMod
theorem _root_.solution (k : Bool) (hn : n ≠ 0) :
    Function.Surjective (uJ k A n) ∧ RingHom.ker (uJ k A n) ≤ (⊥ : Ideal A.U).jacobson := by
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨u, hu⟩ := (RL.uToQ A n).1 (Ideal.Quotient.mk _ z)
    refine ⟨u, ?_⟩
    rw [uJ, RingHom.comp_apply, hu, Ideal.Quotient.factor_mk]
  · have e : A.uToPQ n x = Ideal.Quotient.factor (le_pfil k A n) (uJ k A n x) := by
      rw [uJ, RingHom.comp_apply, factor_factor]
      rfl
    have h0 : x ∈ RingHom.ker (A.uToPQ n) := by
      rw [RingHom.mem_ker, e, RingHom.mem_ker.1 hx, map_zero]
    rw [(RL.uToQ A n).2.2.2 hn] at h0
    exact (Ideal.span_singleton_le_iff_mem _).2 (R.mem_jacobson_of_complete (l : A.U)) h0
end GlobalTheory.CompanionTheory.AcrMod
