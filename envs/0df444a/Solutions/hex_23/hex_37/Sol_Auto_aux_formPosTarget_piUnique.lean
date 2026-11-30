-- Prove2me | solution 1 for Auto.aux_formPosTarget_piUnique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:54.434664+00:00
-- url     : https://prove2.me/submissions/a72fac6d-7446-421a-8165-49ee63ef51b4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (Psi : MKernel 1)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (x : RealVector (d + 1)) (u : RealVector 1 × RealVector 1) :
    aux_formPosTarget d Psi F
      (x, ((MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)).prodCongr
        (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)) u)) =
      Psi u * aux_formPosFiber d F x (u.1 0) * aux_formPosFiber d F x (u.2 0) := by
  apply congrArg (fun z : RealVector 1 × RealVector 1 =>
    Psi z * aux_formPosFiber d F x (z.1 0) * aux_formPosFiber d F x (z.2 0))
  apply Prod.ext <;> funext i
  all_goals
    fin_cases i
    rfl
end Auto
