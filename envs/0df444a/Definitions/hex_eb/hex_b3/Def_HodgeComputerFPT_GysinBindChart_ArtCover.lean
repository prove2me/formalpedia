-- Prove2me | Definitions.hex_eb.hex_b3.Def_HodgeComputerFPT_GysinBindChart_ArtCover
-- name    : HodgeComputerFPT_GysinBindChart_ArtCover
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:38:27.083873+00:00
-- url     : https://prove2.me/theorems/ebb39245-19c6-52f6-9b4b-30a133c9f258
-- title:
--   HodgeComputer definitions: GysinBindChart ArtCover
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindChart_ArtCover` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindChart.lean

import Definitions.hex_24.hex_da.Def_HodgeComputerFPT_GysinBindChart_Core
import Theorems.hex_df.hex_37.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_trans
import Theorems.hex_e9.hex_70.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_covers

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptGysinBindAlg

namespace FptGysinBindChart

/-- Construction of `RectTransData k ℓ hk hℓ` on ANY overlap `W ≤ rectOpen k ⊓ rectOpen ℓ`. -/
def mkRectTransData (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) : RectTransData k ℓ hk hℓ where
  L := rectTransUnit k ℓ hk hℓ
  coord_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.coord_eq k ℓ hk hℓ
  u_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.u_eq k ℓ hk hℓ
  dehom_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.dehom_eq k ℓ hk hℓ
  t_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.t_eq k ℓ hk hℓ
  z5_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.z5_eq k ℓ hk hℓ
  f_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.f_eq k ℓ hk hℓ
  ft_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.ft_eq k ℓ hk hℓ
  G_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.G_eq k ℓ hk hℓ
  omegaTK_eq := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans.omegaTK_eq k ℓ hk hℓ

lemma hρ20 (a : Fin 20) : cov20.open_ a ≤ cov24.open_ (ρ20 a) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.hρ20 a

/-- The 16-open Artinian affine cover `covArt16` of `U₁ ×_K T_K` (`{Q₂, h, 3 Q₁², g₂} × {x_k}`). -/
abbrev covArt16 : FinAffineCover U1_x_TK where
  m := 16
  open_ a := open24 (artIdx (e16.symm a).1, (e16.symm a).2)
  isAffine a := isAffineOpen_open24 _
  covers := by
    rw [eq_top_iff, ← iSup_rectOpen_eq_top]
    refine iSup_le fun k => ?_
    rw [← iSup_basicOpen_eq_of_one_mem (isAffineOpen_rectOpen k)
      (fun j : Fin 4 => cov6Gen (fRect k) (q5Rect k) (artIdx j))
      (HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_covers.{0}.one_mem_span_artRect k)]
    refine iSup_le fun j => ?_
    refine le_iSup_of_le (e16 (j, k)) ?_
    rw [Equiv.symm_apply_apply]
    exact le_refl _

lemma hρArt (a : Fin 16) : covArt16.open_ a ≤ cov24.open_ (ρArt a) := by
  dsimp only [covArt16, cov24, ρArt]
  rw [Equiv.symm_apply_apply]

structure GysinBindChartBridgeClosedBundle : Prop where
  bridge6Cocycle_closed :
    (cechDeRhamComplex sU1xTK cov24).d 7 bridge6Cocycle = 0

structure GysinBindChartBridgeRestrictBundle : Prop where
  bridge6Cocycle_restrict_cov20 :
    (refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (7 : ℤ) bridge6Cocycle =
      (lambda3Cocycle : (cechDeRhamBicomplex sU1xTK cov20).totObj 7) +
        (cechDeRhamBicomplex sU1xTK cov20).totD 6 mu2Cochain
  bridge6Cocycle_restrict_covArt16_apply : ∀ (α : Fin 4 → Fin 16),
    let k0 := (e16.symm (α 0)).2
    let W := opensInter covArt16.open_ α
    let hk0 : W ≤ rectOpen k0 := (opensInter_le covArt16.open_ α 0).trans (open24_le_rectOpen _)
    ((refinementMap sU1xTK cov24 covArt16 ρArt hρArt).f (Int.ofNat 7) bridge6Cocycle :
      (cechDeRhamBicomplex sU1xTK covArt16).totObj 7) 4 3 ⟨rfl⟩ α =
      dtMulOmegaTK4 k0 hk0 (bridge6Scalar k0 hk0
        (artIdx (e16.symm (α 0)).1) (artIdx (e16.symm (α 1)).1)
        (artIdx (e16.symm (α 2)).1) (artIdx (e16.symm (α 3)).1))
  bridge6Scalar_art_0123 :
    ∀ (k0 : Fin 4) {W : U1_x_TK.Opens} (hk0 : W ≤ rectOpen k0),
      (u0 : IsUnit (secRes sU1xTK hk0 (fRect k0 0))) →
      (u1 : IsUnit (secRes sU1xTK hk0 (fRect k0 1))) →
      (u4 : IsUnit (secRes sU1xTK hk0 (fRect k0 4))) →
      (u5 : IsUnit (secRes sU1xTK hk0 (q5Rect k0))) →
      bridge6Scalar k0 hk0 (artIdx 0) (artIdx 1) (artIdx 2) (artIdx 3) =
        secRes sU1xTK hk0 (ftRect k0 1) *
          (secRes sU1xTK hk0 (fRect k0 3) * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1) *
          secRes sU1xTK hk0 (RRect k0)

end FptGysinBindChart


