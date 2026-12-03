-- Prove2me | Definitions.hex_40.hex_a0.Def_HodgeComputerFPT_GysinBindP3_KunnethSpec
-- name    : HodgeComputerFPT_GysinBindP3_KunnethSpec
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:55:52.165374+00:00
-- url     : https://prove2.me/theorems/40a068d5-acab-5da8-b0af-5c44f7c927a6
-- title:
--   HodgeComputer definitions: GysinBindP3 KunnethSpec
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindP3_KunnethSpec` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindP3.lean

import Definitions.hex_b3.hex_7a.Def_HodgeComputerFPT_GysinBindP3_Public2
import Definitions.hex_7f.hex_17.Def_HodgeComputerFormal_CechDeRham_KunnethPushforwardAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

structure GysinBindP3KunnethBundle : Prop where
  kunnethPushforward_natural_right :
    ∀ {L : Type} [Field L] [CharZero L]
      {X Y Y' P P' : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [Y'.IsSeparated]
      [P.IsSeparated] [P'.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
      {sY' : Y' ⟶ Spec (CommRingCat.of L)} {sP : P ⟶ Spec (CommRingCat.of L)}
      {sP' : P' ⟶ Spec (CommRingCat.of L)}
      {D' : KProdData sX sY' sP'} {D : KProdData sX sY sP}
      (F : KProdHom D' D), F.fX = 𝟙 X →
      ∀ (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
        (hY' : Nonempty (FinAffineCover Y')) (hP : Nonempty (FinAffineCover P))
        (hP' : Nonempty (FinAffineCover P')) (p d : ℕ)
        (tr' : H_dR sY' hY' (Int.ofNat d) →ₗ[L] L)
        (z : H_dR sP hP (Int.ofNat (p + d))),
        kunnethPushforward D' hX hY' hP' p d tr' (H_dR_pullback F.hP hP' hP (Int.ofNat (p + d)) z) =
          kunnethPushforward D hX hY hP p d (tr'.comp (H_dR_pullback F.hY hY' hY (Int.ofNat d))) z
  kunnethPushforward_bridge6_eq_r1OneForm :
    ∀ (S : ArtSysR1), S.f = gensArtR1 → S.d = degsArt4 →
      ∀ (trFun : H_dR sTK ⟨tkCover4⟩ 6 → K)
        (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
        (htr_smul : ∀ (c : K) (x : H_dR sTK ⟨tkCover4⟩ 6), trFun (c • x) = c * trFun x),
        (∀ y : H_dR sTK ⟨tkCover4⟩ 6,
          trFun (H_dR_pullback omegaTK_comp_sTK_P3 ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y) →
        (∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
          trFun (H_dR_pullback piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass S.hN e he)) =
            if e = diagExpP3 S.N then 1 else 0) →
        kunnethPushforward prodDataU1xTK ⟨curveU1Cover1⟩ ⟨tkCover4⟩ ⟨cov24⟩ 1 6
            (mkHdRLinMap ⟨tkCover4⟩ 6 trFun htr_add htr_smul) bridge6Class =
          (-(1 / 3 : K)) • r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N))

end FptGysinBindP3


