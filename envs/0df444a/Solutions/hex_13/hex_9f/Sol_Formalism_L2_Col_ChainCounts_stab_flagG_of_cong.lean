-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.stab_flagG_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:37:53.18785+00:00
-- url     : https://prove2.me/submissions/ea1f06e6-ef9a-4a15-9db2-b73f80e5b12c

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_9d.hex_ed.Thm_Formalism_L2_Col_ChainCounts_mem_stabL_iff
import Theorems.hex_a0.hex_f7.Thm_Formalism_L2_Col_ChainCounts_flagG_le
import Theorems.hex_46.hex_ac.Thm_Formalism_L2_Col_ChainCounts_mem_flagG_of_qinv
import Theorems.hex_f3.hex_8e.Thm_Formalism_L2_Col_ChainCounts_bvecG_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {n c : ℕ} {κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hs : κ ∈ stabL E (n + c) (LocE.lamY P (qOf P) n c fun i => i + 1))
    (hc : ∀ x ∈ LocE.lamY P (qOf P) n c (fun i => i + 1), ((qOf P : E))⁻¹ • (κ x - x) ∈ LocE.lamY P (qOf P) n c fun i => i + 1)
    (k₀ s : ℕ) :
    κ ∈ stabL E (n + c) (LocE.flagG P (qOf P) k₀ n c s) ∧
      ∀ s', κ (LocE.bvecG E (qOf P) k₀ n c s') - LocE.bvecG E (qOf P) k₀ n c s' ∈ LocE.flagG P (qOf P) k₀ n c s := by
  refine ⟨mem_stabL_iff.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun s' => mem_flagG_of_qinv P k₀ n c s (hc _ (bvecG_mem P k₀ n c s'))⟩
  · have hxΛ : x ∈ LocE.lamY P (qOf P) n c fun i => i + 1 := (mem_stabL_iff.1 hs x).1 (flagG_le P k₀ n c s hx)
    have h1 := mem_flagG_of_qinv P k₀ n c s (hc x hxΛ)
    have : x = κ x - (κ x - x) := by abel
    rw [this]
    exact sub_mem hx h1
  · have hxΛ := flagG_le P k₀ n c s hx
    have h1 := mem_flagG_of_qinv P k₀ n c s (hc x hxΛ)
    have : κ x = (κ x - x) + x := by abel
    rw [this]
    exact add_mem h1 hx
end Formalism.L2.Col.ChainCounts
