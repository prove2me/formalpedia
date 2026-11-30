-- Prove2me | solution 1 for Auto.aux_memW0_const_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:20:50.206493+00:00
-- url     : https://prove2.me/submissions/84447093-c1d6-4172-9295-586afb08287b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_9e.hex_a6.Thm_Auto_aux_inductPositiveTerms_memW0ConstMulNonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasureSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : MemW0 f) (c : ℝ) (hc : 0 ≤ c) :
    MemW0 (fun x => c * f x) :=
  aux_inductPositiveTerms.memW0ConstMulNonneg hf c hc
end Auto
