-- Prove2me | solution 1 for GlobalTheory.TopStep.prinCong_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:57:11.618222+00:00
-- url     : https://prove2.me/submissions/5b75c08a-772f-474c-9c13-19f91765f2f8

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Theorems.hex_a8.hex_d6.Thm_GlobalTheory_TopStep_intAt_pow
import Theorems.hex_16.hex_70.Thm_GlobalTheory_TopStep_intAt_nat
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero
import Theorems.hex_40.hex_7e.Thm_GlobalTheory_TopStep_smul_mem_locP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.TopStep
theorem _root_.solution {c c' : ℕ} (h : c ≤ c') : prinCong n P c' ≤ prinCong n P c := fun k hk x hx => by
  have h1 := smul_mem_locP (intAt_pow (intAt_nat (P := P) (qOf P)) (c' - c)) (hk x hx)
  rw [smul_smul] at h1
  have hq := qOf_ne_zero (P := P)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : ((qOf P : E) ^ (c + d - c) * ((qOf P : E) ^ (c + d))⁻¹) = ((qOf P : E) ^ c)⁻¹ := by
    rw [Nat.add_sub_cancel_left, pow_add]
    field_simp
  rwa [e] at h1
end GlobalTheory.TopStep
