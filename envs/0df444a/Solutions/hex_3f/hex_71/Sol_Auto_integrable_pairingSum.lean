-- Prove2me | solution 1 for Auto.integrable_pairingSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:21:07.219315+00:00
-- url     : https://prove2.me/submissions/7fde53e8-3bf2-41d2-8304-dc40dfa15cfc

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_95.hex_d8.Thm_Auto_integrable_symForm_mul

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (i j k l : Fin N) :
    Integrable (fun x ↦ pairingSum f i j k l x) μ :=
  ((integrable_symForm_mul hf i j k l).add (integrable_symForm_mul hf i k j l)).add
    (integrable_symForm_mul hf i l j k)
end Auto
