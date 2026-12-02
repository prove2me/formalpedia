-- Prove2me | Definitions.hex_a3.hex_e0.Def_HodgeComputerFormal_CechDeRham_KunnethInductionAPI
-- name    : HodgeComputerFormal_CechDeRham_KunnethInductionAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:30:49.207305+00:00
-- url     : https://prove2.me/theorems/a3e0268b-389e-55c0-b33f-b9b311699306
-- title:
--   KunnethInductionAPI: Thin Re-Export of Scheme-Level Künneth Quasi-Isomorphism
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_KunnethInductionAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethInduction.lean

import Definitions.hex_9b.hex_f2.Def_HodgeComputerFormal_CechDeRham_KunnethInduction
import Theorems.hex_d6.hex_6c.Thm_HodgeComputer_Formal_CechDeRham_kunnethInduction_qi

/-!
# KunnethInductionAPI: Thin Re-Export of Scheme-Level Künneth Quasi-Isomorphism
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits TensorProduct

namespace HodgeComputer.CechDeRham

universe u

theorem kunnethChainMap_isQuasiIso {K : Type u} [Field K] {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y) :
    (kunnethChainMap D U V).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethInduction_qi.{u} D U V

end HodgeComputer.CechDeRham


