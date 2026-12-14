-- Prove2me | solution 1 for GlobalTheory.LatValUnr.not_isUnit_natCast
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T21:11:14.970942+00:00
-- url     : https://prove2.me/submissions/de26406b-a784-486e-9432-f0f49e28cc31

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityUnramifiedOfJetIntegralit
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatValUnr
theorem solution {E : Type} [Field E] [NumberField E] {d : ℕ} (hd : d.Prime) : ¬ IsUnit (d : 𝓞 E) := by
  intro hu
  have h1 := hu.map (Algebra.norm ℤ (S := NumberField.RingOfIntegers E))
  rw [show ((d : NumberField.RingOfIntegers E)) = algebraMap ℤ (NumberField.RingOfIntegers E) (d : ℤ) by simp,
    Algebra.norm_algebraMap] at h1
  rw [Int.isUnit_iff] at h1
  have hn : 0 < Module.finrank ℤ (NumberField.RingOfIntegers E) := Module.finrank_pos
  have h2 := hd.two_le
  have h3 : (d : ℤ) ≤ (d : ℤ) ^ Module.finrank ℤ (NumberField.RingOfIntegers E) :=
    _root_.le_self_pow₀ (by exact_mod_cast hd.one_le) hn.ne'
  omega
