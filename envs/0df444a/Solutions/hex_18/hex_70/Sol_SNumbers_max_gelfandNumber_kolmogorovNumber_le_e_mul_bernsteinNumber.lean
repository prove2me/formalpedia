-- Prove2me | solution 1 for SNumbers.max_gelfandNumber_kolmogorovNumber_le_e_mul_bernsteinNumber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T06:32:50.439809+00:00
-- url     : https://prove2.me/submissions/2641bc1f-230b-481f-a86c-fdec47770502

module
public import Definitions.hex_89.hex_07.Def_SNumbers_Inequalities
public import Definitions.hex_d9.hex_38.Def_SNumbers_PiLpCoordinates
public import Definitions.hex_9f.hex_5e.Def_BasicResults_Determinant
public import Definitions.hex_87.hex_55.Def_BasicResults_SVD
public import Definitions.hex_85.hex_69.Def_SNumbers_MaxDifference
public import Theorems.hex_d6.hex_c4.Thm_SNumbers_max_gelfandNumber_kolmogorovNumber_le_e_mul_sn
public import Theorems.hex_6d.hex_f6.Thm_SNumbers_isSNumberSequence_bernsteinNumber


set_option autoImplicit true
@[expose] public section
public section
universe u
open ContinuousLinearMap
open scoped Pointwise
open SNumbers
variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y : Type u}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
namespace SNumbers
theorem _root_.solution
    (S : X →L[𝕜] Y) (n : ℕ) :
    max (gelfandNumber S n) (kolmogorovNumber S n)
      ≤ Real.exp 1 * ((n : ℝ) + 1) * bernsteinNumber S n :=
  max_gelfandNumber_kolmogorovNumber_le_e_mul_sn
    isSNumberSequence_bernsteinNumber S n
end SNumbers
