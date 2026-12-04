-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerAcr.roots_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:24:54.950455+00:00
-- url     : https://prove2.me/submissions/1cd64cc4-8ff9-4784-aba1-04fa65eb32ed

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_b5.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingUniversalPropertyStatement
import Definitions.hex_a8.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleLiftingOfNilIdeal
import Definitions.hex_46.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLift
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerAcr
namespace GlobalTheory.CompanionTheory.TowerAcr
theorem _root_.solution {B : Type} [CommRing B] {l n : ℕ} (hl : l.Prime) (hn : n ≠ 0) (hln : (l : B) ^ n = 0) (J : Ideal B)
    (hJ : ∀ u ∈ J, u ^ l ∈ Ideal.span {(l : B)}) (x y : ℕ → B) (hx : ∀ m, x (m + 1) ^ l = x m)
    (hy : ∀ m, y (m + 1) ^ l = y m) (hxy : ∀ m, x m - y m ∈ J) : x = y := by
  funext m
  have hB : ∀ a b : B, a - b ∈ J → (l : B) ∣ a ^ l - b ^ l := by
    intro a b hab
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl b (a - b)
    have hab' : b + (a - b) = a := by ring
    rw [hab'] at hr
    have hu := hJ _ hab
    rw [Ideal.mem_span_singleton] at hu
    rw [hr]
    have hrw : b ^ l + (a - b) ^ l + (l : B) * b * (a - b) * r - b ^ l
        = (a - b) ^ l + (l : B) * (b * (a - b) * r) := by ring
    rw [hrw]
    exact dvd_add hu (dvd_mul_right _ _)
  have key : ∀ z : ℕ → B, (∀ m, z (m + 1) ^ l = z m) → ∀ k, z (m + k) ^ (l ^ k) = z m := by
    intro z hz k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, hz, ih]
  have hd : (l : B) ∣ x (m + (n + 1)) ^ l - y (m + (n + 1)) ^ l := hB _ _ (hxy _)
  have hdiv := dvd_sub_pow_of_dvd_sub hd n
  rw [← pow_mul, ← pow_mul, ← pow_succ', key x hx (n + 1), key y hy (n + 1)] at hdiv
  have hz : (l : B) ^ (n + 1) = 0 := by rw [pow_succ, hln, zero_mul]
  rw [hz, zero_dvd_iff, sub_eq_zero] at hdiv
  exact hdiv
end GlobalTheory.CompanionTheory.TowerAcr
