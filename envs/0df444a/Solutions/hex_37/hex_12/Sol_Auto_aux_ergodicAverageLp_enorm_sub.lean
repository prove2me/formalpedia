-- Prove2me | solution 1 for Auto.aux_ergodicAverageLp_enorm_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:37:57.371349+00:00
-- url     : https://prove2.me/submissions/13b17c9f-d557-4e30-8eab-245d3eeb363f

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n N M : ℕ} (hn : 0 < n)
    (S : aux_ErgodicSystem X μ n) (f : Fin n → X → ℂ)
    (hf : ∀ i, MemLp (f i) (2 * n) μ) :
    ‖aux_ergodicAverageLp hn S f hf N -
        aux_ergodicAverageLp hn S f hf M‖ₑ =
      eLpNorm (fun x ↦ aux_ergodicAverage S N f x -
        aux_ergodicAverage S M f x) 2 μ := by
  let hN := aux_ergodicAverage_memLp_two hn S f hf (N := N)
  let hM := aux_ergodicAverage_memLp_two hn S f hf (N := M)
  rw [show aux_ergodicAverageLp hn S f hf N =
      hN.toLp (aux_ergodicAverage S N f) by rfl,
    show aux_ergodicAverageLp hn S f hf M =
      hM.toLp (aux_ergodicAverage S M f) by rfl]
  rw [← MemLp.toLp_sub hN hM]
  exact Lp.enorm_toLp (hN.sub hM)
end Auto
