-- Prove2me | Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:17:14.106186+00:00
-- url     : https://prove2.me/theorems/14235965-8182-5497-9d98-c5254a57fe90
-- title:
--   PSegre Base
-- statement:
--   Definitions and structural lemmas for PSegre Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (joinVec joinChart oneBlock pullDeg locIn modelPts)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
section Local
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
end Local
section Segre
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)
def segreChart (d c : ∀ k, ι k) : ∀ k, Sum.elim (fun _ : Unit => ∀ k, ι k) ι k :=
  joinChart (fun _ : Unit => d) c
theorem ne_zero_of_segreVec {d : ∀ k, ι k} (hd : segreVec y d ≠ 0) (k : K) : y ⟨k, d k⟩ ≠ 0 :=
  Finset.prod_ne_zero_iff.mp hd k (Finset.mem_univ k)
theorem segreVec_update [DecidableEq K] (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (k : K) (i : ι k) :
    segreVec y (Function.update c k i) = y ⟨k, i⟩ / y ⟨k, c k⟩ * segreVec y c := by
  unfold segreVec
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun k' => y ⟨k', c k'⟩) (Finset.mem_univ k)]
  have e : ∏ k' ∈ Finset.univ.erase k, y ⟨k', Function.update c k i k'⟩ =
      ∏ k' ∈ Finset.univ.erase k, y ⟨k', c k'⟩ :=
    Finset.prod_congr rfl fun k' hk' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk')]
  rw [e, Function.update_self]
  field_simp [hc k]
theorem exists_mul_pow_mem [DecidableEq K] (d c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {x : Ω}
    (hx : x ∈ chartRingOver S (segreJoin y) (segreChart d c)) :
    ∃ n : ℕ, x * (segreVec y c / segreVec y d) ^ n ∈
      chartRingOver S (oneBlock (segreVec y)) (fun _ : Unit => d) := by
  set B := chartRingOver S (oneBlock (segreVec y)) (fun _ : Unit => d)
  have hu : segreVec y c / segreVec y d ∈ B := Algebra.subset_adjoin ⟨⟨(), c⟩, rfl⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨⟨⟩ | k, i⟩, rfl⟩ := hx
    · exact ⟨0, by rw [pow_zero, mul_one]; exact Algebra.subset_adjoin ⟨⟨(), i⟩, rfl⟩⟩
    · refine ⟨1, ?_⟩
      rw [pow_one]
      change y ⟨k, i⟩ / y ⟨k, c k⟩ * (segreVec y c / segreVec y d) ∈ B
      rw [mul_div_assoc', ← segreVec_update y c hc k i]
      exact Algebra.subset_adjoin ⟨⟨(), Function.update c k i⟩, rfl⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact B.algebraMap_mem r⟩
  | add x x' _ _ ihx ihx' =>
    obtain ⟨n, hn⟩ := ihx
    obtain ⟨m, hm⟩ := ihx'
    refine ⟨n + m, ?_⟩
    have e : (x + x') * (segreVec y c / segreVec y d) ^ (n + m) =
        x * (segreVec y c / segreVec y d) ^ n * (segreVec y c / segreVec y d) ^ m +
          x' * (segreVec y c / segreVec y d) ^ m * (segreVec y c / segreVec y d) ^ n := by ring
    rw [e]
    exact add_mem (mul_mem hn (pow_mem hu m)) (mul_mem hm (pow_mem hu n))
  | mul x x' _ _ ihx ihx' =>
    obtain ⟨n, hn⟩ := ihx
    obtain ⟨m, hm⟩ := ihx'
    refine ⟨n + m, ?_⟩
    have e : (x * x') * (segreVec y c / segreVec y d) ^ (n + m) =
        x * (segreVec y c / segreVec y d) ^ n * (x' * (segreVec y c / segreVec y d) ^ m) := by ring
    rw [e]
    exact mul_mem hn hm
theorem segre_diag_le_block [DecidableEq K] (d : ∀ k, ι k) (hd : segreVec y d ≠ 0) :
    chartRingOver S (segreJoin y) (segreChart d d) ≤
      chartRingOver S (oneBlock (segreVec y)) (fun _ : Unit => d) := by
  intro x hx
  obtain ⟨n, hn⟩ := exists_mul_pow_mem y d d (ne_zero_of_segreVec y hd) hx
  rwa [div_self hd, one_pow, mul_one] at hn
end Segre
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


