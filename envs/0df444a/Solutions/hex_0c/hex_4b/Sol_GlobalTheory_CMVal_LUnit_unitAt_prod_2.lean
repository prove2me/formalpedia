-- Prove2me | solution 2 for GlobalTheory.CMVal.LUnit.unitAt_prod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T23:00:15.960341+00:00
-- url     : https://prove2.me/submissions/32c6c25a-6a7d-4fac-8bb7-2d524c2693d1

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFMulPosPrincipal
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_57.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegersOfMemHatO
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValCoordOfMemHatOUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LUnit
theorem unitAt_mul_aux {l : ℕ} {a b : ℂ} (ha : UnitAt l a) (hb : UnitAt l b) : UnitAt l (a * b) := by
  obtain ⟨ha0, ⟨m, hm, hi⟩, ⟨m', hm', hi'⟩⟩ := ha
  obtain ⟨hb0, ⟨n, hn, hj⟩, ⟨n', hn', hj'⟩⟩ := hb
  refine ⟨mul_ne_zero ha0 hb0, ⟨m * n, Nat.Coprime.mul_left hm hn, ?_⟩, ⟨m' * n', Nat.Coprime.mul_left hm' hn', ?_⟩⟩
  · have e : ((m * n : ℕ) : ℂ) * (a * b) = ((m : ℂ) * a) * ((n : ℂ) * b) := by push_cast; ring
    rw [e]; exact hi.mul hj
  · have e : ((m' * n' : ℕ) : ℂ) * (a * b)⁻¹ = ((m' : ℂ) * a⁻¹) * ((n' : ℂ) * b⁻¹) := by
      push_cast; rw [mul_inv]; ring
    rw [e]; exact hi'.mul hj'

theorem unitAt_one_aux (l : ℕ) : UnitAt l 1 :=
  ⟨one_ne_zero, ⟨1, Nat.coprime_one_left l, by simpa using isIntegral_one⟩,
    ⟨1, Nat.coprime_one_left l, by simpa using isIntegral_one⟩⟩

theorem solution {l : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, UnitAt l (f i)) :
    UnitAt l (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using unitAt_one_aux l
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact unitAt_mul_aux (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

