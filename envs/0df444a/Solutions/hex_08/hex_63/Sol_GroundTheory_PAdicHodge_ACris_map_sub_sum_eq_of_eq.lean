-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.map_sub_sum_eq_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:30:00.936405+00:00
-- url     : https://prove2.me/submissions/8d68cde0-0cd6-4970-ae9a-b0e06fc92d5f

import Mathlib
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr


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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {R : Type*} [CommRing R]
omit hp
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (F : R →+* R) {n : ℕ} (a L : Fin n → R) (ha : ∀ i, F (a i) = a i)
    (hL : ∀ i, F (L i) = (p : R) * L i) {y : R} (hy : F y = (p : R) * y) :
    F (y - ∑ i, a i * L i) = (p : R) * (y - ∑ i, a i * L i) := by
  rw [map_sub, map_sum, hy, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ha, hL]; ring
end GroundTheory.PAdicHodge.ACris
