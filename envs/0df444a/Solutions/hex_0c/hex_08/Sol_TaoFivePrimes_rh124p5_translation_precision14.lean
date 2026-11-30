-- Prove2me | solution 1 for TaoFivePrimes.rh124p5_translation_precision14
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-27T22:50:15.543629+00:00
-- url     : https://prove2.me/submissions/c927cc3d-7759-4af1-bd12-175b7de02055

import Definitions.hex_d6.hex_7f.Def_TaoFivePrimes_RH320TranslationArithmetic
import Definitions.hex_f5.hex_cf.Def_TaoFivePrimes_RH124p5RoundedCoefficients14
import Theorems.hex_57.hex_92.Thm_TaoFivePrimes_rh124p5_translation_precision_group0
import Theorems.hex_eb.hex_9c.Thm_TaoFivePrimes_rh124p5_translation_precision_group1
import Theorems.hex_79.hex_84.Thm_TaoFivePrimes_rh124p5_translation_precision_group2
import Theorems.hex_ca.hex_2c.Thm_TaoFivePrimes_rh124p5_translation_precision_group3
import Theorems.hex_9a.hex_89.Thm_TaoFivePrimes_rh124p5_translation_precision_group4
import Theorems.hex_4f.hex_b5.Thm_TaoFivePrimes_rh124p5_translation_precision_group5
import Theorems.hex_94.hex_f5.Thm_TaoFivePrimes_rh124p5_translation_precision_group6
import Theorems.hex_24.hex_11.Thm_TaoFivePrimes_rh124p5_translation_precision_group7
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem solution : ∀ n : Fin 40,
    (if n.val<22 then (1:ℤ) else if n.val<25 then 10 else if n.val<30 then 10^4 else 10^10) *
      |(10^14:ℤ)*RH320TranslationArithmetic.numerator 249 (10^40) n.val-
        TaoFivePrimes_RH124p5RoundedCoefficients14.getD n.val 0*(RH320TranslationArithmetic.denominator:ℤ)| ≤
          (RH320TranslationArithmetic.denominator:ℤ) := by
  intro n
  fin_cases n
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group0 (⟨0,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group0 (⟨1,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group0 (⟨2,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group0 (⟨3,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group0 (⟨4,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group1 (⟨0,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group1 (⟨1,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group1 (⟨2,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group1 (⟨3,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group1 (⟨4,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group2 (⟨0,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group2 (⟨1,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group2 (⟨2,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group2 (⟨3,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group2 (⟨4,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group3 (⟨0,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group3 (⟨1,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group3 (⟨2,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group3 (⟨3,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group3 (⟨4,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group4 (⟨0,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group4 (⟨1,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group4 (⟨2,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group4 (⟨3,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group4 (⟨4,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group5 (⟨0,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group5 (⟨1,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group5 (⟨2,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group5 (⟨3,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group5 (⟨4,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group6 (⟨0,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group6 (⟨1,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group6 (⟨2,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group6 (⟨3,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group6 (⟨4,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group7 (⟨0,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group7 (⟨1,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group7 (⟨2,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group7 (⟨3,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_precision_group7 (⟨4,by norm_num⟩:Fin 5)
