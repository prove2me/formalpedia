-- Prove2me | solution 1 for ssc_d1_shifted_lift
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:29.0598+00:00
-- url     : https://prove2.me/submissions/3249039e-9474-4f7c-8d5c-4004ea50b193

import Definitions.hex_8b.hex_82.Def_SscGridKernel
import Theorems.hex_5d.hex_fc.Thm_ssc_d1_cauchy_integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


theorem solution {a : ℕ} (b t r : Ssc.D1.Grid a) :
    ∃ P : Polynomial Ssc.D1.dyadicIntegers, P.map Ssc.D1.dyadicIntegers.subtype=Ssc.D1.shiftedWeight b t r := by
  obtain ⟨d,odd,Q,scaled⟩ := ssc_d1_cauchy_integral a b t r
  have nonzero : d≠0 := by obtain ⟨w,hw⟩ := odd; omega
  have inv : ((d:ℚ)⁻¹) ∈ Ssc.D1.dyadicIntegers := by
    change padicNorm 2 ((d:ℚ)⁻¹) ≤ 1
    have hd : padicNorm 2 (d:ℚ)=1 := by
      apply (padicNorm.int_eq_one_iff d).mpr
      rintro ⟨k,hk⟩
      obtain ⟨w,hw⟩ := odd
      norm_num at hk
      omega
    rw [← one_div,padicNorm.div,padicNorm.one,hd]
    norm_num
  let c : Ssc.D1.dyadicIntegers := ⟨(d:ℚ)⁻¹,inv⟩
  refine ⟨Polynomial.C c * Q.map (Int.castRingHom _),?_⟩
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map]
  have comp : Ssc.D1.dyadicIntegers.subtype.comp (Int.castRingHom Ssc.D1.dyadicIntegers)=Int.castRingHom ℚ := by ext z; simp
  rw [comp,←scaled,←mul_assoc,←map_mul]
  have cc : Ssc.D1.dyadicIntegers.subtype c*(d:ℚ)=1 :=
    inv_mul_cancel₀ (by exact_mod_cast nonzero)
  rw [cc,map_one,one_mul]
