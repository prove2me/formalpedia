-- Prove2me | solution 1 for Superorthogonal.CDW.cone_sqfct_estimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:09:33.522783+00:00
-- url     : https://prove2.me/submissions/158256d2-7305-43f3-b082-af77d85d2527

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_9a.hex_c0.Def_LeanSuperorthogonality_Auto_MainTheorem
public import Definitions.hex_09.hex_d8.Def_LeanSuperorthogonality_Auto_PointwiseEstimate
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Definitions.hex_6b.hex_d9.Def_LeanSuperorthogonality_Theorems
public import Theorems.hex_74.hex_89.Thm_Auto_cone_sqfct_estimate


set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
open Superorthogonal
open MeasureTheory Nat Set Complex SchwartzMap Function FourierTransform
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α)
variable {ι : Type*}
variable {r : ℕ}
open Superorthogonal.CDW
namespace Superorthogonal.CDW
theorem _root_.solution {N : ℕ} {f : Fin N → 𝓢(ℝ^3, ℂ)}
    (hf : ∀ j, support (fourier (f j)) ⊆ conic_sector j) :
    eLpNorm (∑ j, f j) 4 volume ≤
      ENNReal.ofReal (46 * (1 + Real.log N) ^ ((1 : ℝ) / 4)) *
        eLpNorm (sqfct (fun j x ↦ f j x)) 4 volume :=
  Auto.cone_sqfct_estimate hf
end Superorthogonal.CDW
