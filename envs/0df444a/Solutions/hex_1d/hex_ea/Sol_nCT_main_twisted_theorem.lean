-- Prove2me | solution 1 for nCT.main_twisted_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:22:28.028428+00:00
-- url     : https://prove2.me/submissions/c890b536-2da7-4929-bd2e-05a620872010

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Definitions.hex_cc.hex_4e.Def_LeanNct_Auto_Tao
public import Definitions.hex_3a.hex_f0.Def_LeanNct_Theorems
public import Theorems.hex_17.hex_94.Thm_Auto_aux_nCT_main_twisted_theorem


set_option autoImplicit true
@[expose] public section
open nCT
public section
noncomputable section
open MeasureTheory Set ENNReal Filter
open scoped SchwartzMap Topology
variable {n : ℕ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace nCT
theorem _root_.solution (hn : 2 ≤ n) {J : ℕ}
    {t : Fin (J + 1) → ℝ} (ht : ∀ i, 0 < t i) (ht' : StrictMono t)
    {f : Fin n → 𝓢(ℝ^n, ℝ)} (hf : ∀ i, eLpNorm (f i) (2 ^ min n (i + 2)) volume = 1) :
    ∑ j : Fin J, eLpNorm (𝐀 (t (j.succ))  (𝟙 (Icc 0 1)) (f ·)
      - 𝐀 (t j.castSucc) (𝟙 (Icc 0 1)) (f ·)) 2 volume ^ 2
        ≤ 2 ^ 666 * J ^ (1 - (2 : ℝ) ^ (-(n : ℝ) + 2)) :=
  Auto.aux_nCT_main_twisted_theorem hn ht ht' hf
end nCT
