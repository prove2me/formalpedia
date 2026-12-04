-- Prove2me | solution 1 for GlobalTheory.CongLevel.sclLat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:44:44.269078+00:00
-- url     : https://prove2.me/submissions/78e78b2e-7e88-4f18-90b0-df964568f86e

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Theorems.hex_0f.hex_1d.Thm_GlobalTheory_CongLevel_mem_sclLat
import Theorems.hex_d7.hex_79.Thm_GlobalTheory_CongLevel_intAt_nat
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.CongLevel
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
namespace GlobalTheory.CongLevel
theorem _root_.solution (hq : (q : E) ≠ 0) (N : ℕ) (e : ℕ → ℤ) (p : ℕ → Prop) [DecidablePred p] :
    LocE.sclLat P q N (fun l => e l + if p l then 1 else 0) ≤ LocE.sclLat P q N e := by
  intro x hx
  rw [mem_sclLat] at hx ⊢
  intro l
  have h := hx l
  by_cases hp : p l.1
  · rw [if_pos hp] at h
    have h2 := (intAt_nat P q).mul h
    convert h2 using 1
    rw [zpow_add₀ hq, zpow_one]
    have := zpow_ne_zero (e l.1) hq
    field_simp
  · rw [if_neg hp, add_zero] at h
    exact h
end GlobalTheory.CongLevel
