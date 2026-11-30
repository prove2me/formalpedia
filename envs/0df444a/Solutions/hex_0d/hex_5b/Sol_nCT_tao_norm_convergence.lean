-- Prove2me | solution 1 for nCT.tao_norm_convergence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:31:19.178174+00:00
-- url     : https://prove2.me/submissions/c442927b-a642-4299-aa72-87157a0f81be

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Definitions.hex_cc.hex_4e.Def_LeanNct_Auto_Tao
public import Definitions.hex_3a.hex_f0.Def_LeanNct_Theorems
public import Theorems.hex_0b.hex_86.Thm_Auto_tao_norm_convergence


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
theorem _root_.solution
    {n : ℕ} [IsProbabilityMeasure μ]
    {T : Fin n → X → X} (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (hT' : ∀ i j x, T i (T j x) = T j (T i x))
    (hT'' : ∀ i, Function.Bijective (T i))
    {f : Fin n → X → ℂ} (hf : ∀ i, MemLp (f i) ∞ μ) :
    ∃ g : X → ℂ, MemLp g 2 μ ∧
      Tendsto (fun N ↦ eLpNorm (nCT.multipleErgodicAverage f T N - g) 2 μ) atTop (𝓝 0) :=
  Auto.tao_norm_convergence hT hT' hT'' hf
end nCT
