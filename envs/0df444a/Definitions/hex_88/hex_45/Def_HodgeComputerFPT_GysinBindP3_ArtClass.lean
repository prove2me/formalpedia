-- Prove2me | Definitions.hex_88.hex_45.Def_HodgeComputerFPT_GysinBindP3_ArtClass
-- name    : HodgeComputerFPT_GysinBindP3_ArtClass
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:55:43.198788+00:00
-- url     : https://prove2.me/theorems/88452709-eccc-5fcc-9dba-7dc3425ce5eb
-- title:
--   HodgeComputer definitions: GysinBindP3 ArtClass
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindP3_ArtClass` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindP3.lean

import Definitions.hex_cd.hex_a3.Def_HodgeComputerFPT_GysinBindP3_Matrix
import Definitions.hex_b3.hex_7a.Def_HodgeComputerFPT_GysinBindP3_Public2
import Theorems.hex_62.hex_58.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_mat_closed

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

namespace ArtSysR1

def artClassU1xP3 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    H_dR sU1xP3 ⟨rectP3Cover⟩ 7 :=
  H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ S.cov32 7
    ((cechDeRhamComplex sU1xP3 S.cov32).mkH 7 (S.matCocycle32 P)
      (HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.matCocycle32_closed S P hP))

end ArtSysR1

structure GysinBindP3BridgeAuxBundle : Prop where
  artClassU1xP3_eq_artCocycle16P3 : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)),
    S.artClassU1xP3 P hP =
      H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ S.covArt16P3 7
        ((cechDeRhamComplex sU1xP3 S.covArt16P3).mkH 7 (S.artCocycle16P3 P)
          (HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.artCocycle16P3_closed S P hP))
  artClassU1xP3_eq_stdCocycle4P3 : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)),
    S.artClassU1xP3 P hP =
      H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ rectP3Cover 7
        ((cechDeRhamComplex sU1xP3 rectP3Cover).mkH 7 (S.stdCocycle4P3 P)
          (HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.stdCocycle4P3_closed S P hP))
  dehom_gensArtR1 : ∀ (k j : Fin 4), dehom k (gensArtR1 j) = cov6Gen (fRect k) (q5Rect k) (artIdx j)
  testNumR1P3_isHomogeneous : testNumR1P3.IsHomogeneous ((∑ j : Fin 4, degsArt4 j) - 4)
  dehom_testNumR1P3 : ∀ (k : Fin 4),
    dehom k testNumR1P3 =
      -(dehom k Q1_R1) * dehom k (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2) * ftRect k 1
  idOmegaU1_preimage_covArt16 : ∀ (a : Fin 16), idOmegaU1 ⁻¹ᵁ covArt16.open_ a = covArt16.open_ a
  idPiU1_preimage_covArt16P3 : ∀ (S : ArtSysR1), S.f = gensArtR1 → ∀ (a : Fin 16),
    idPiU1 ⁻¹ᵁ S.covArt16P3.open_ a = covArt16.open_ a
  deRhamPullback_idOmegaU1_dtMulOmegaTK4 : ∀ (k : Fin 4) {V W : U1_x_TK.Opens}
    (hV : V ≤ rectOpen k) (hW : W ≤ rectOpen k) (hWV : W ≤ idOmegaU1 ⁻¹ᵁ V) (c : Sec sU1xTK V),
    deRhamMap (secPullback HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_sU1xTK hWV) 4
        (dtMulOmegaTK4 k hV c) =
      dtMulOmegaTK4 k hW (zeta3K • secPullback HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_sU1xTK hWV c)
  deRhamPullback_idPiU1_dtMulOmegaP3 : ∀ (k : Fin 4) {V : U1_x_P3.Opens} {W : U1_x_TK.Opens}
    (hV : V ≤ rectP3 k) (hW : W ≤ rectOpen k) (hWV : W ≤ idPiU1 ⁻¹ᵁ V) (c : Sec sU1xP3 V),
    deRhamMap (secPullback idPiU1_comp_sU1xP3 hWV) 4 (dtMulOmegaP3 k hV c) =
      dtMulOmegaTK4 k hW (-(3 * secRes sU1xTK hW (uRect k) ^ 2 * secPullback idPiU1_comp_sU1xP3 hWV c))

structure GysinBindP3BridgeAvgBundle : Prop where
  artClassU1xP3_eq_artCocycle16P3 : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)),
    S.artClassU1xP3 P hP =
      H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ S.covArt16P3 7
        ((cechDeRhamComplex sU1xP3 S.covArt16P3).mkH 7 (S.artCocycle16P3 P)
          (HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.artCocycle16P3_closed S P hP))
  artClassU1xP3_eq_stdCocycle4P3 : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)),
    S.artClassU1xP3 P hP =
      H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ rectP3Cover 7
        ((cechDeRhamComplex sU1xP3 rectP3Cover).mkH 7 (S.stdCocycle4P3 P)
          (HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.stdCocycle4P3_closed S P hP))
  testNumR1P3_isHomogeneous : testNumR1P3.IsHomogeneous ((∑ j : Fin 4, degsArt4 j) - 4)
  bridge6Class_omega_sum_eq_neg_idPiU1_artClass : ∀ (S : ArtSysR1),
    S.f = gensArtR1 → ∀ (hd : S.d = degsArt4),
    bridge6Class +
      H_dR_pullback HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7 bridge6Class +
      H_dR_pullback HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7
        (H_dR_pullback HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_omega.idOmegaU1_comp_sU1xTK ⟨cov24⟩ ⟨cov24⟩ 7 bridge6Class) =
      -(H_dR_pullback idPiU1_comp_sU1xP3 ⟨cov24⟩ ⟨rectP3Cover⟩ 7
        (S.artClassU1xP3 testNumR1P3 (by rw [hd]; exact testNumR1P3_isHomogeneous)))

structure GysinBindP3Cup43AuxBundle : Prop where
  P_mul_detA_homog : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1),
    P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4) → (P * S.A.det).IsHomogeneous (4 * S.N - 4)
  cechCup_10_33_eq_zero_of_ne :
    ∀ {Z : Scheme.{0}} (sZ : Z ⟶ SpecK) (U : FinAffineCover Z)
      (X1 : (cechDeRhamBicomplex sZ U).totObj 1) (X2 : (cechDeRhamBicomplex sZ U).totObj 6),
      (∀ {p q : ℕ} (hpq : PLift (p + q = 1)), ¬ (p = 1 ∧ q = 0) → ∀ α, X1 p q hpq α = 0) →
      (∀ {p q : ℕ} (hpq : PLift (p + q = 6)), ¬ (p = 3 ∧ q = 3) → ∀ α, X2 p q hpq α = 0) →
      ∀ {p q : ℕ} (hpq : PLift (p + q = 1 + 6)), ¬ (p = 4 ∧ q = 3) → ∀ α,
        cechCup sZ U 1 6 X1 X2 p q hpq α = 0
  cechCup_10_33_43 :
    ∀ {Z : Scheme.{0}} {sZ : Z ⟶ SpecK} (U : FinAffineCover Z)
      (X : (cechDeRhamBicomplex sZ U).totObj 1)
      (Y : (cechDeRhamBicomplex sZ U).totObj 6),
      (∀ γ, X 0 1 ⟨rfl⟩ γ = 0) →
      ∀ (α : Fin 4 → Fin U.m),
      cechCup sZ U 1 6 X Y 4 3 ⟨rfl⟩ α =
        deRhamWedge K (Sec sZ (U.inter α)) 1 3
          (deRhamSecRes sZ (opensInter_le_awFront (q₁ := 0) (q₂ := 3) U.open_ α) 1 (X 1 0 ⟨rfl⟩ (α ∘ awFront 0 3)))
          (deRhamSecRes sZ (opensInter_le_awBack (q₁ := 0) (q₂ := 3) U.open_ α) 3 (Y 3 3 ⟨rfl⟩ (α ∘ awBack 0 3)))

structure GysinBindP3Cup43Bundle : Prop where
  P_mul_detA_homog : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1),
    P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4) → (P * S.A.det).IsHomogeneous (4 * S.N - 4)
  cechCup_10_33_eq_zero_of_ne :
    ∀ {Z : Scheme.{0}} (sZ : Z ⟶ SpecK) (U : FinAffineCover Z)
      (X1 : (cechDeRhamBicomplex sZ U).totObj 1) (X2 : (cechDeRhamBicomplex sZ U).totObj 6),
      (∀ {p q : ℕ} (hpq : PLift (p + q = 1)), ¬ (p = 1 ∧ q = 0) → ∀ α, X1 p q hpq α = 0) →
      (∀ {p q : ℕ} (hpq : PLift (p + q = 6)), ¬ (p = 3 ∧ q = 3) → ∀ α, X2 p q hpq α = 0) →
      ∀ {p q : ℕ} (hpq : PLift (p + q = 1 + 6)), ¬ (p = 4 ∧ q = 3) → ∀ α,
        cechCup sZ U 1 6 X1 X2 p q hpq α = 0
  artClassU1xP3_cup_43 : ∀ (S : ArtSysR1) (c : R1) (e : Fin 4 →₀ ℕ) (α : Fin 4 → Fin 4),
    let P1 := pullbackChainMap prodDataU1xP3.h₁ rectP3Cover curveU1Cover1 (fun _ => 0)
      (fun k => prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let P2 := pullbackChainMap prodDataU1xP3.h₂ rectP3Cover p3StdCover id
      (fun k => prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let k0 := α 0
    let W := opensInter rectP3Cover.open_ α
    let hk0 : W ≤ rectP3 k0 := opensInter_le rectP3Cover.open_ α 0
    ∀ (hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk0 (coordP3 k0 (α r)) ^ S.N)),
    cechCup sU1xP3 rectP3Cover 1 6
        (P1.f (Int.ofNat 1) (r1OneFormCocycle c :
          (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1)))
        (P2.f (Int.ofNat 6) (stdEulerCocycle S.N e :
          (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6))) 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0
        (secRes sU1xP3 hk0 (fromR1P3 k0 c) *
          ((permDetR (Sec sU1xP3 W) α * ∏ j : Fin 4, secRes sU1xP3 hk0 (coordP3 k0 j) ^ e j) *
            ∏ r : Fin 4, (hu r).unit⁻¹.1))

end FptGysinBindP3


