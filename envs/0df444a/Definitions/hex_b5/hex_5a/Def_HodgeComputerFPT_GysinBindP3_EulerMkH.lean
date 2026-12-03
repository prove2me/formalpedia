-- Prove2me | Definitions.hex_b5.hex_5a.Def_HodgeComputerFPT_GysinBindP3_EulerMkH
-- name    : HodgeComputerFPT_GysinBindP3_EulerMkH
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:55:45.03503+00:00
-- url     : https://prove2.me/theorems/b55a76cf-c1f2-5344-be75-ec574e309e34
-- title:
--   HodgeComputer definitions: GysinBindP3 EulerMkH
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindP3_EulerMkH` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindP3.lean

import Definitions.hex_b3.hex_7a.Def_HodgeComputerFPT_GysinBindP3_Public2

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

structure GysinBindP3EulerMkHBundle : Prop where
  stdEulerCocycle_d6 : ∀ {N : ℕ}, 1 ≤ N → ∀ (e : Fin 4 →₀ ℕ), ∑ j : Fin 4, e j = 4 * N - 4 →
    (cechDeRhamComplex sP3 p3StdCover).d (Int.ofNat 6)
      (stdEulerCocycle N e : (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6)) = 0
  stdEulerClass_eq_mkH6 : ∀ {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * N - 4),
    stdEulerClass hN e he = H_dR_equiv sP3 ⟨p3StdCover⟩ p3StdCover (Int.ofNat 6)
      ((cechDeRhamComplex sP3 p3StdCover).mkH (Int.ofNat 6)
        (stdEulerCocycle N e : (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6))
        (stdEulerCocycle_d6 hN e he))

end FptGysinBindP3


