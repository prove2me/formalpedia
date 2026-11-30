-- Prove2me | solution 1 for Auto.aux_reductionGamma_orientation_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:55:30.002362+00:00
-- url     : https://prove2.me/submissions/fc96a358-bb83-4cc9-b6b3-e14ff4f06582

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) :
    (aux_reductionGamma hn D h w b hb m).orientation (0 : Fin 2) = w.bracket.orientation b := by
  unfold aux_reductionGamma
  change Fin.lastCases (n := 1) (motive := fun _ : Fin 2 => Fin 2) (0 : Fin 2)
    (fun _ : Fin 1 => w.bracket.orientation b) ((0 : Fin 1).castSucc) = _
  rw [Fin.lastCases_castSucc]
end Auto
