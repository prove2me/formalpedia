-- Prove2me | solution 1 for Auto.mToK_terminalFibreIntegral_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:01:37.283368+00:00
-- url     : https://prove2.me/submissions/a7a17bc1-d36a-4e05-a396-cc5acf25a3af

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_b6.hex_21.Thm_Auto_mToK_terminalFibreIntegral

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {k : ℕ} (hk : 1 ≤ k)
    (M : MKernel k) (hM : MemW0 M) (z : RealVector k × ℝ) :
    (∫ q : ℝ, mToK k hk M (z.1, z.2 - q)) =
      ∫ p : RealVector k, M (z.1 + p, p) := by
  cases k with
  | zero => omega
  | succ d =>
    have hhk : hk = Nat.succ_le_succ (Nat.zero_le d) := Subsingleton.elim _ _
    subst hhk
    exact mToK_terminalFibreIntegral d M hM z
end Auto
