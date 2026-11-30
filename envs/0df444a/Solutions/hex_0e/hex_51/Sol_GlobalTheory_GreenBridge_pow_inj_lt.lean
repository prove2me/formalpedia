-- Prove2me | solution 1 for GlobalTheory.GreenBridge.pow_inj_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:28:14.586477+00:00
-- url     : https://prove2.me/submissions/df2ff98f-81a4-4f1d-87db-ccb0792686b7

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedMemRange
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_GreenBridge_root_pow
import Theorems.hex_13.hex_c8.Thm_GlobalTheory_GreenExists_pow_eq_self_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GreenBridge
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq
open scoped Classical
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.GreenBridge
theorem _root_.solution {P : (ZMod g)[X]} (hP : Irreducible P) {x : Fbar g} (hx : aeval x P = 0) {i j : ℕ}
    (hij : i < j) (hj : j < P.natDegree) : x ^ g ^ i ≠ x ^ g ^ j := fun h => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h2 : (x ^ g ^ i) ^ g ^ (m + 1) = x ^ g ^ i := by
    rw [← pow_mul, ← pow_add, ← add_assoc, ← h]
  have := Nat.le_of_dvd (Nat.succ_pos m) ((GlobalTheory.GreenExists.pow_eq_self_iff hP (root_pow hx i) _).1 h2)
  omega
end GlobalTheory.GreenBridge
