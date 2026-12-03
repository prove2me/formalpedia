-- Prove2me | Definitions.hex_a9.hex_b5.Def_HodgeComputerFPT_PurityThreefoldAPI
-- name    : HodgeComputerFPT_PurityThreefoldAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:01:47.635529+00:00
-- url     : https://prove2.me/theorems/a9b596fa-d578-51bd-86ab-9cf02cbf7b9d
-- title:
--   HodgeComputer definitions: PurityThreefoldAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityThreefoldAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityThreefold.lean

import Definitions.hex_86.hex_7e.Def_HodgeComputerFPT_PurityThreefold_Core
import Theorems.hex_8c.hex_a2.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityThreefold_main

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open FptNormContactMap

namespace FptCech

open HodgeComputer.CechDeRham

universe u

theorem H_dR_support_vanish_cyclicThreefold {K : Type u} [Field K] [CharZero K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    {F G : MvPolynomial (Fin 4) K} {dF dG : ℕ}
    (hF : F.IsHomogeneous dF) (hG : G.IsHomogeneous dG)
    (hdF : 0 < dF) (hdG : 0 < dG)
    (hFG : IsRelPrime F G) (hHG : IsRelPrime H G) :
    letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    let U_FG : (Proj (CyclicGradRing.grade K H)).Opens :=
      Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase (H := H) (H * F)) ⊔
      Proj.basicOpen (CyclicGradRing.grade K H) (CyclicGradRing.ofBase (H := H) G)
    ∀ (hTH : Nonempty (FinAffineCover (Proj (CyclicGradRing.grade K H))))
      (hUFG : Nonempty (FinAffineCover U_FG.toScheme)) (q : ℤ), q < 4 →
      Subsingleton (H_dR_support (j := U_FG.ι) (sX := sTH hH) rfl hTH hUFG q) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_main.{u}).H_dR_support_vanish_cyclicThreefold hH hSmooth hF hG hdF hdG hFG hHG

end FptCech


