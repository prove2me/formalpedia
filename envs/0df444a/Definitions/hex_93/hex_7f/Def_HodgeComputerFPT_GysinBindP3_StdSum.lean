-- Prove2me | Definitions.hex_93.hex_7f.Def_HodgeComputerFPT_GysinBindP3_StdSum
-- name    : HodgeComputerFPT_GysinBindP3_StdSum
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:56:24.394088+00:00
-- url     : https://prove2.me/theorems/937f03b1-4a9f-5ebd-9ac0-579dc65a5e70
-- title:
--   HodgeComputer definitions: GysinBindP3 StdSum
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindP3_StdSum` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindP3.lean

import Definitions.hex_88.hex_45.Def_HodgeComputerFPT_GysinBindP3_ArtClass

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

structure GysinBindP3StdSumBundle : Prop where
  r1OneFormClass_zero : r1OneFormClass 0 = 0
  r1OneFormCocycle_d1 : ∀ c : R1,
    (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).d (Int.ofNat 1)
      (r1OneFormCocycle c : (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1)) = 0
  r1OneFormClass_eq_mkH1 : ∀ c : R1,
    r1OneFormClass c = H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ curveU1Cover1 (Int.ofNat 1)
      ((cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).mkH (Int.ofNat 1)
        (r1OneFormCocycle c : (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1))
        (r1OneFormCocycle_d1 c))
  stdCocycle4P3_eq_sum_cechCup : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1),
    P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4) →
    let P1 := pullbackChainMap prodDataU1xP3.h₁ rectP3Cover curveU1Cover1 (fun _ => 0)
      (fun k => prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let P2 := pullbackChainMap prodDataU1xP3.h₂ rectP3Cover p3StdCover id
      (fun k => prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let x1 : R1 → (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1) :=
      fun c => r1OneFormCocycle c
    let y2 : (Fin 4 →₀ ℕ) → (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6) :=
      fun e => stdEulerCocycle S.N e
    (S.stdCocycle4P3 P : (cechDeRhamComplex sU1xP3 rectP3Cover).obj (Int.ofNat 7)) =
      ∑ e ∈ (P * S.A.det).support,
        cechCup sU1xP3 rectP3Cover 1 6
          (P1.f (Int.ofNat 1) (x1 ((P * S.A.det).coeff e)))
          (P2.f (Int.ofNat 6) (y2 e))

end FptGysinBindP3


