-- Prove2me | Definitions.hex_9d.hex_97.Def_HodgeComputerFormal_CechDeRham_KunnethAPI
-- name    : HodgeComputerFormal_CechDeRham_KunnethAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:35:39.192313+00:00
-- url     : https://prove2.me/theorems/9d970bf8-b657-5750-a87b-e97ef607b9d4
-- title:
--   KunnethAPI: Thin Re-Exports of Canonical de Rham Künneth Laws
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_KunnethAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Kunneth.lean

import Definitions.hex_03.hex_0a.Def_HodgeComputerFormal_CechDeRham_Kunneth
import Theorems.hex_4a.hex_ef.Thm_HodgeComputer_Formal_CechDeRham_kunneth_laws

/-!
# KunnethAPI: Thin Re-Exports of Canonical de Rham Künneth Laws
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section HdRAPI

variable {K : Type u} [Field K]
variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
  [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]

lemma H_dR_kunnethMap_eq_choice (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P)) (n : ℕ) :
    H_dR_kunnethMap D hX hY hP n =
      kunnethCoverMap D hX hY hP (Classical.choice hX) (Classical.choice hY) n :=
  HodgeComputer.Formal.CechDeRham.kunneth_laws.{u}.H_dR_kunnethMap_eq_choice D hX hY hP n

theorem kunnethCoverMap_natural {X' Y' P' : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sY' : Y' ⟶ Spec (CommRingCat.of K)}
    {sP' : P' ⟶ Spec (CommRingCat.of K)} [X'.IsSeparated] [Y'.IsSeparated] [P'.IsSeparated]
    {D' : KProdData sX' sY' sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hX' : Nonempty (FinAffineCover X')) (hY' : Nonempty (FinAffineCover Y'))
    (hP' : Nonempty (FinAffineCover P')) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U' : FinAffineCover X') (U : FinAffineCover X)
    (V' : FinAffineCover Y') (V : FinAffineCover Y)
    (ρU : Fin U'.m → Fin U.m) (hρU : ∀ i, U'.open_ i ≤ F.fX ⁻¹ᵁ U.open_ (ρU i))
    (ρV : Fin V'.m → Fin V.m) (hρV : ∀ i, V'.open_ i ≤ F.fY ⁻¹ᵁ V.open_ (ρV i)) (n : ℕ) :
    H_dR_pullback F.hP hP' hP (Int.ofNat n) ∘ₗ kunnethCoverMap D hX hY hP U V n =
      kunnethCoverMap D' hX' hY' hP' U' V' n ∘ₗ
        totTensorMap (fun p => H_dR_pullback F.hX hX' hX (Int.ofNat p))
          (fun q => H_dR_pullback F.hY hY' hY (Int.ofNat q)) n :=
  HodgeComputer.Formal.CechDeRham.kunneth_laws.{u}.kunnethCoverMap_natural F hX' hY' hP' hX hY hP U' U V' V ρU hρU ρV hρV n

theorem kunnethCoverMap_eq (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U₁ U₂ : FinAffineCover X) (V₁ V₂ : FinAffineCover Y) (n : ℕ) :
    kunnethCoverMap D hX hY hP U₁ V₁ n = kunnethCoverMap D hX hY hP U₂ V₂ n :=
  HodgeComputer.Formal.CechDeRham.kunneth_laws.{u}.kunnethCoverMap_eq D hX hY hP U₁ U₂ V₁ V₂ n

theorem H_dR_kunnethMap_eq_cover (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U : FinAffineCover X) (V : FinAffineCover Y) (n : ℕ) :
    H_dR_kunnethMap D hX hY hP n =
      (H_dR_equiv sP hP (D.cover U V) (Int.ofNat n)).toLinearMap ∘ₗ
        (kunnethChainMap D U V).mapH (Int.ofNat n) ∘ₗ
        kunnethAlgMap (cechDeRhamComplex sX U) (cechDeRhamComplex sY V)
          (cechDeRhamComplex_isNatSupported sX U) (cechDeRhamComplex_isNatSupported sY V) n ∘ₗ
        totTensorMap (fun p => (H_dR_equiv sX hX U (Int.ofNat p)).symm.toLinearMap)
          (fun q => (H_dR_equiv sY hY V (Int.ofNat q)).symm.toLinearMap) n :=
  HodgeComputer.Formal.CechDeRham.kunneth_laws.{u}.H_dR_kunnethMap_eq_cover D hX hY hP U V n

lemma H_dR_kunnethMap_eq_cover_apply (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U : FinAffineCover X) (V : FinAffineCover Y) (n : ℕ) (z : HdRTensor sX hX sY hY n) :
    H_dR_kunnethMap D hX hY hP n z =
      H_dR_equiv sP hP (D.cover U V) (Int.ofNat n)
        ((kunnethChainMap D U V).mapH (Int.ofNat n)
          (kunnethAlgMap (cechDeRhamComplex sX U) (cechDeRhamComplex sY V)
            (cechDeRhamComplex_isNatSupported sX U) (cechDeRhamComplex_isNatSupported sY V) n
            (fun p q h => TensorProduct.map
              (H_dR_equiv sX hX U (Int.ofNat p)).symm.toLinearMap
              (H_dR_equiv sY hY V (Int.ofNat q)).symm.toLinearMap (z p q h)))) :=
  LinearMap.congr_fun (H_dR_kunnethMap_eq_cover D hX hY hP U V n) z

theorem H_dR_kunnethMap_natural {X' Y' P' : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sY' : Y' ⟶ Spec (CommRingCat.of K)}
    {sP' : P' ⟶ Spec (CommRingCat.of K)} [X'.IsSeparated] [Y'.IsSeparated] [P'.IsSeparated]
    {D' : KProdData sX' sY' sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hX' : Nonempty (FinAffineCover X')) (hY' : Nonempty (FinAffineCover Y'))
    (hP' : Nonempty (FinAffineCover P')) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P)) (n : ℕ) :
    H_dR_pullback F.hP hP' hP (Int.ofNat n) ∘ₗ H_dR_kunnethMap D hX hY hP n =
      H_dR_kunnethMap D' hX' hY' hP' n ∘ₗ
        totTensorMap (fun p => H_dR_pullback F.hX hX' hX (Int.ofNat p))
          (fun q => H_dR_pullback F.hY hY' hY (Int.ofNat q)) n :=
  HodgeComputer.Formal.CechDeRham.kunneth_laws.{u}.H_dR_kunnethMap_natural F hX' hY' hP' hX hY hP n

lemma H_dR_kunnethMap_natural_apply {X' Y' P' : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sY' : Y' ⟶ Spec (CommRingCat.of K)}
    {sP' : P' ⟶ Spec (CommRingCat.of K)} [X'.IsSeparated] [Y'.IsSeparated] [P'.IsSeparated]
    {D' : KProdData sX' sY' sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hX' : Nonempty (FinAffineCover X')) (hY' : Nonempty (FinAffineCover Y'))
    (hP' : Nonempty (FinAffineCover P')) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P)) (n : ℕ)
    (z : HdRTensor sX hX sY hY n) :
    H_dR_pullback F.hP hP' hP (Int.ofNat n) (H_dR_kunnethMap D hX hY hP n z) =
      H_dR_kunnethMap D' hX' hY' hP' n
        (fun p q h => TensorProduct.map
          (H_dR_pullback F.hX hX' hX (Int.ofNat p))
          (H_dR_pullback F.hY hY' hY (Int.ofNat q)) (z p q h)) :=
  LinearMap.congr_fun (H_dR_kunnethMap_natural F hX' hY' hP' hX hY hP n) z

end HdRAPI

end HodgeComputer.CechDeRham


