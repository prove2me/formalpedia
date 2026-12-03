-- Prove2me | Definitions.hex_66.hex_74.Def_HodgeComputerFPT_GysinBindP3API
-- name    : HodgeComputerFPT_GysinBindP3API
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:02:34.553855+00:00
-- url     : https://prove2.me/theorems/6674100c-2de1-5996-b903-2eb098617192
-- title:
--   HodgeComputer definitions: GysinBindP3API
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindP3API` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindP3.lean

import Definitions.hex_40.hex_a0.Def_HodgeComputerFPT_GysinBindP3_KunnethSpec
import Theorems.hex_54.hex_d4.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_kunneth

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

theorem kunnethPushforward_natural_right {L : Type} [Field L] [CharZero L]
    {X Y Y' P P' : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [Y'.IsSeparated]
    [P.IsSeparated] [P'.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sY' : Y' ⟶ Spec (CommRingCat.of L)} {sP : P ⟶ Spec (CommRingCat.of L)}
    {sP' : P' ⟶ Spec (CommRingCat.of L)}
    {D' : KProdData sX sY' sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hFX : F.fX = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hY' : Nonempty (FinAffineCover Y')) (hP : Nonempty (FinAffineCover P))
    (hP' : Nonempty (FinAffineCover P')) (p d : ℕ)
    (tr' : H_dR sY' hY' (Int.ofNat d) →ₗ[L] L)
    (z : H_dR sP hP (Int.ofNat (p + d))) :
    kunnethPushforward D' hX hY' hP' p d tr' (H_dR_pullback F.hP hP' hP (Int.ofNat (p + d)) z) =
      kunnethPushforward D hX hY hP p d (tr'.comp (H_dR_pullback F.hY hY' hY (Int.ofNat d))) z :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_kunneth.kunnethPushforward_natural_right
    F hFX hX hY hY' hP hP' p d tr' z

theorem kunnethPushforward_bridge6_eq_r1OneForm (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hd : S.d = degsArt4)
    (trFun : H_dR sTK ⟨tkCover4⟩ 6 → K)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : K) (x : H_dR sTK ⟨tkCover4⟩ 6), trFun (c • x) = c * trFun x)
    (htr_omega : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback omegaTK_comp_sTK_P3 ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_pi : ∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
      trFun (H_dR_pullback piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass S.hN e he)) =
        if e = diagExpP3 S.N then 1 else 0) :
    kunnethPushforward prodDataU1xTK ⟨curveU1Cover1⟩ ⟨tkCover4⟩ ⟨cov24⟩ 1 6
        (mkHdRLinMap ⟨tkCover4⟩ 6 trFun htr_add htr_smul) bridge6Class =
      (-(1 / 3 : K)) • r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_kunneth.kunnethPushforward_bridge6_eq_r1OneForm
    S hf hd trFun htr_add htr_smul htr_omega htr_pi

end FptGysinBindP3


