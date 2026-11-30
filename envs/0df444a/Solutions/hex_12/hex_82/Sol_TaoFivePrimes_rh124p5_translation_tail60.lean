-- Prove2me | solution 1 for TaoFivePrimes.rh124p5_translation_tail60
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-27T22:50:15.878719+00:00
-- url     : https://prove2.me/submissions/00fa46e9-9763-4232-ab83-0250306e0985

import Definitions.hex_d6.hex_7f.Def_TaoFivePrimes_RH320TranslationArithmetic
import Definitions.hex_f5.hex_cf.Def_TaoFivePrimes_RH124p5RoundedCoefficients14
import Theorems.hex_f8.hex_e7.Thm_TaoFivePrimes_rh124p5_translation_tail_group0
import Theorems.hex_4a.hex_83.Thm_TaoFivePrimes_rh124p5_translation_tail_group1
import Theorems.hex_af.hex_85.Thm_TaoFivePrimes_rh124p5_translation_tail_group2
import Theorems.hex_09.hex_0c.Thm_TaoFivePrimes_rh124p5_translation_tail_group3
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem solution : ∀ n : Fin 20,
    (10^32:ℤ)*|RH320TranslationArithmetic.numerator 249 (10^40) (n.val+40)| ≤
      (RH320TranslationArithmetic.denominator:ℤ) := by
  intro n
  fin_cases n
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group0 (⟨0,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group0 (⟨1,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group0 (⟨2,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group0 (⟨3,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group0 (⟨4,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group1 (⟨0,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group1 (⟨1,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group1 (⟨2,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group1 (⟨3,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group1 (⟨4,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group2 (⟨0,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group2 (⟨1,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group2 (⟨2,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group2 (⟨3,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group2 (⟨4,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group3 (⟨0,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group3 (⟨1,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group3 (⟨2,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group3 (⟨3,by norm_num⟩:Fin 5)
  · simpa using TaoFivePrimes.rh124p5_translation_tail_group3 (⟨4,by norm_num⟩:Fin 5)
