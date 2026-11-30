-- Prove2me | solution 1 for Auto.aux_mainTwisted_phiTwo_memLp_of_phiFour_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:53:20.578632+00:00
-- url     : https://prove2.me/submissions/0d21a07b-00c1-4473-ba77-95ec2ca3f8cd

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_54.hex_cd.Thm_Auto_aux_mainTwisted_oneRescaled_memLp
public import Theorems.hex_e6.hex_ef.Thm_Auto_MemW0_memLp
public import Theorems.hex_88.hex_f1.Thm_Auto_phiFourSchwartz_apply


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (k : ℤ)
    (heq : windowBasedBumpFunctions.phiTwo b k =
      -aux_oneRescaled ((2 : ℝ) ^ k) (windowBasedBumpFunctions.phiFour b k)) :
    MemLp (windowBasedBumpFunctions.phiTwo b k) 2 volume := by
  have hfour : MemLp (windowBasedBumpFunctions.phiFour b k) 2 volume := by
    let p := phiFourSchwartz b k
    have hp : MemLp (fun x ↦ p x) 2 volume := p.memLp 2
    convert hp using 1
    funext x
    exact (phiFourSchwartz_apply b k x).symm
  rw [heq]
  exact (aux_mainTwisted_oneRescaled_memLp hfour (by positivity : 0 < (2 : ℝ) ^ k)).neg
end Auto
