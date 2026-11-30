-- Prove2me | solution 1 for Auto.aux_mainBumpOneLong_average_aestronglyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:09.209744+00:00
-- url     : https://prove2.me/submissions/797230c6-814b-4b79-ae19-8b47c9dff4bd

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) (t : ℝ) :
    AEStronglyMeasurable
      (twistedAverageAtScale t (fun s ↦ phi s) (fun i x ↦ f i x)) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : E × ℝ → ℝ := fun z ↦
    t⁻¹ * phi (t⁻¹ * z.2) * ∏ i,
      f i (z.1 + z.2 • WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  have hKcont : Continuous K := by
    dsimp [K]
    fun_prop
  have hKmeas : AEStronglyMeasurable K ((volume : Measure E).prod volume) :=
    hKcont.aestronglyMeasurable
  have hI : AEStronglyMeasurable (fun x : E ↦ ∫ s : ℝ, K (x, s)) volume := by
    simpa only [Measure.volume_eq_prod] using hKmeas.integral_prod_right'
  apply hI.congr
  filter_upwards [] with x
  rfl
end Auto
