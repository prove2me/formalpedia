-- Prove2me | Definitions.hex_7f.hex_17.Def_HodgeComputerFormal_CechDeRham_KunnethPushforwardAPI
-- name    : HodgeComputerFormal_CechDeRham_KunnethPushforwardAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:43:51.384531+00:00
-- url     : https://prove2.me/theorems/7f17abb4-4f02-5312-b5bf-fe5a3fff5244
-- title:
--   KunnethPushforwardAPI: Thin Re-Exports of Cup Associativity, Künneth Pushforward, & Eigenspace Collapse
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_KunnethPushforwardAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethPushforward.lean

import Definitions.hex_82.hex_9b.Def_HodgeComputerFormal_CechDeRham_KunnethPushforward1
import Theorems.hex_39.hex_5b.Thm_HodgeComputer_Formal_CechDeRham_kunnethPushforward_cup_assoc
import Theorems.hex_7b.hex_b4.Thm_HodgeComputer_Formal_CechDeRham_kunnethPushforward_proj
import Theorems.hex_ad.hex_c1.Thm_HodgeComputer_Formal_CechDeRham_kunnethPushforward_eigen

/-!
# KunnethPushforwardAPI: Thin Re-Exports of Cup Associativity, Künneth Pushforward, & Eigenspace Collapse
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u

theorem cechCup_assoc {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X) (l m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj l)
    (y : (cechDeRhamBicomplex sX U).totObj m)
    (z : (cechDeRhamBicomplex sX U).totObj n) :
    cechTotCast (cechDeRhamBicomplex sX U) (Nat.add_assoc l m n)
        (cechCup sX U (l + m) n (cechCup sX U l m x y) z) =
      cechCup sX U l (m + n) x (cechCup sX U m n y z) :=
  HodgeComputer.Formal.CechDeRham.kunnethPushforward_cup_assoc.{u}.cechCup_assoc sX U l m n x y z

theorem H_dR_cup_assoc {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X)) (l m n : ℕ)
    (a : H_dR sX hX (Int.ofNat l)) (b : H_dR sX hX (Int.ofNat m)) (c : H_dR sX hX (Int.ofNat n)) :
    H_dR_cast sX hX (congrArg Int.ofNat (Nat.add_assoc l m n))
        (H_dR_cup sX hX (l + m) n (H_dR_cup sX hX l m a b) c) =
      H_dR_cup sX hX l (m + n) a (H_dR_cup sX hX m n b c) :=
  HodgeComputer.Formal.CechDeRham.kunnethPushforward_cup_assoc.{u}.H_dR_cup_assoc sX hX l m n a b c

section FieldPushforwardAPI

variable {K : Type u} [Field K]
variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
  [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]

theorem H_dR_kunnethMap_single_tmul (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p q : ℕ)
    (u : H_dR sX hX (Int.ofNat p)) (v : H_dR sY hY (Int.ofNat q)) :
    H_dR_kunnethMap D hX hY hP (p + q)
        (HdRTensor.single sX hX sY hY p q (u ⊗ₜ[K] v)) =
      H_dR_cup sP hP p q
        (H_dR_pullback D.h₁ hP hX (Int.ofNat p) u)
        (H_dR_pullback D.h₂ hP hY (Int.ofNat q) v) :=
  HodgeComputer.Formal.CechDeRham.kunnethPushforward_proj.{u}.H_dR_kunnethMap_single_tmul D hX hY hP p q u v

lemma H_dR_kunnethMap_cast (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) {m n : ℕ} (h : m = n)
    (z : HdRTensor sX hX sY hY m) :
    H_dR_kunnethMap D hX hY hP n (HdRTensor.cast sX hX sY hY h z) =
      H_dR_cast sP hP (congrArg Int.ofNat h) (H_dR_kunnethMap D hX hY hP m z) :=
  HodgeComputer.Formal.CechDeRham.kunnethPushforward_proj.{u}.H_dR_kunnethMap_cast D hX hY hP h z

theorem kunnethPushforward_natural_left {X' P' : Scheme.{u}}
    [X'.IsSeparated] [P'.IsSeparated]
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
    {D' : KProdData sX' sY sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hFY : F.fY = 𝟙 Y)
    (hX' : Nonempty (FinAffineCover X')) (hP' : Nonempty (FinAffineCover P'))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p d : ℕ)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (z : H_dR sP hP (Int.ofNat (p + d))) :
    H_dR_pullback F.hX hX' hX (Int.ofNat p) (kunnethPushforward D hX hY hP p d tr z) =
      kunnethPushforward D' hX' hY hP' p d tr
        (H_dR_pullback F.hP hP' hP (Int.ofNat (p + d)) z) :=
  HodgeComputer.Formal.CechDeRham.kunnethPushforward_proj.{u}.kunnethPushforward_natural_left F hFY hX' hP' hX hY hP p d tr z

lemma H_dR_cup_kunneth_single_pullback (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p' q' q₂ : ℕ)
    (t : H_dR sX hX (Int.ofNat p') ⊗[K] H_dR sY hY (Int.ofNat q'))
    (w : H_dR sY hY (Int.ofNat q₂)) :
    H_dR_cast sP hP (congrArg Int.ofNat (Nat.add_assoc p' q' q₂))
        (H_dR_cup sP hP (p' + q') q₂
          (H_dR_kunnethMap D hX hY hP (p' + q') (HdRTensor.single sX hX sY hY p' q' t))
          (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w)) =
      H_dR_kunnethMap D hX hY hP (p' + (q' + q₂))
        (HdRTensor.single sX hX sY hY p' (q' + q₂)
          (TensorProduct.map LinearMap.id (LinearMap.flip (H_dR_cup sY hY q' q₂) w) t)) :=
  HodgeComputer.Formal.CechDeRham.kunnethPushforward_proj.{u}.H_dR_cup_kunneth_single_pullback D hX hY hP p' q' q₂ t w

theorem kunnethPushforward_cup_pullback (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (u : H_dR sX hX (Int.ofNat p)) (v : H_dR sY hY (Int.ofNat q₁))
    (w : H_dR sY hY (Int.ofNat q₂)) :
    kunnethPushforward D hX hY hP p d tr
        (H_dR_cast sP hP (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
          (H_dR_cup sP hP (p + q₁) q₂
            (H_dR_kunnethMap D hX hY hP (p + q₁) (HdRTensor.single sX hX sY hY p q₁ (u ⊗ₜ[K] v)))
            (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) =
      tr (H_dR_cast sY hY (congrArg Int.ofNat hq)
        (H_dR_cup sY hY q₁ q₂ v w)) • u :=
  HodgeComputer.Formal.CechDeRham.kunnethPushforward_proj.{u}.kunnethPushforward_cup_pullback D hX hY hP p q₁ q₂ d hq tr u v w

theorem kunnethPushforward_cup_pullback_eq (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (z : H_dR sP hP (Int.ofNat (p + q₁))) (w : H_dR sY hY (Int.ofNat q₂)) :
    kunnethPushforward D hX hY hP p d tr
        (H_dR_cast sP hP (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
          (H_dR_cup sP hP (p + q₁) q₂ z (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) =
      (TensorProduct.rid K (H_dR sX hX (Int.ofNat p)))
        ((tr ∘ₗ (H_dR_cast sY hY (congrArg Int.ofNat hq)).toLinearMap ∘ₗ
            LinearMap.flip (H_dR_cup sY hY q₁ q₂) w).lTensor (H_dR sX hX (Int.ofNat p))
          (HdRTensor.proj sX hX sY hY p q₁ rfl
            ((H_dR_kunnethEquiv D hX hY hP (p + q₁)).symm z))) :=
  HodgeComputer.Formal.CechDeRham.kunnethPushforward_proj.{u}.kunnethPushforward_cup_pullback_eq D hX hY hP p q₁ q₂ d hq tr z w

lemma HdRTensor_proj_ne_zero_of_kunnethPushforward_cup_pullback_ne_zero (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (z : H_dR sP hP (Int.ofNat (p + q₁))) (w : H_dR sY hY (Int.ofNat q₂))
    (hne : kunnethPushforward D hX hY hP p d tr
        (H_dR_cast sP hP (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
          (H_dR_cup sP hP (p + q₁) q₂ z (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) ≠ 0) :
    HdRTensor.proj sX hX sY hY p q₁ rfl ((H_dR_kunnethEquiv D hX hY hP (p + q₁)).symm z) ≠ 0 :=
  HodgeComputer.Formal.CechDeRham.kunnethPushforward_proj.{u}.HdRTensor_proj_ne_zero_of_kunnethPushforward_cup_pullback_ne_zero
    D hX hY hP p q₁ q₂ d hq tr z w hne

theorem kunneth_eigenspace_collapse (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    {ω : Y ⟶ Y} (hω : ω ≫ sY = sY) (Hω : KProdHom D D)
    (hHωX : Hω.fX = 𝟙 X) (hHωY : Hω.fY = ω)
    (lam : K) (n q₀ : ℕ) (hq₀ : q₀ ≤ n)
    (hvan : ∀ q : ℕ, q ≠ q₀ →
      Subsingleton (LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q) - lam • LinearMap.id)))
    (z : H_dR sP hP (Int.ofNat n))
    (hz : H_dR_pullback Hω.hP hP hP (Int.ofNat n) z = lam • z) :
    (∀ (p q : ℕ) (h : p + q = n), q ≠ q₀ →
      HdRTensor.proj sX hX sY hY p q h ((H_dR_kunnethEquiv D hX hY hP n).symm z) = 0) ∧
    HdRTensor.proj sX hX sY hY (n - q₀) q₀ (by omega) ((H_dR_kunnethEquiv D hX hY hP n).symm z) ∈
      LinearMap.range (TensorProduct.map
        (LinearMap.id : H_dR sX hX (Int.ofNat (n - q₀)) →ₗ[K] H_dR sX hX (Int.ofNat (n - q₀)))
        (LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q₀) - lam • LinearMap.id)).subtype) :=
  HodgeComputer.Formal.CechDeRham.kunnethPushforward_eigen.{u}.kunneth_eigenspace_collapse D hX hY hP hω Hω hHωX hHωY lam n q₀ hq₀ hvan z hz

theorem kunneth_bi_eigenspace_collapse (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    {ω σ : Y ⟶ Y} (hω : ω ≫ sY = sY) (hσ : σ ≫ sY = sY)
    (Hω Hσ : KProdHom D D)
    (hHωX : Hω.fX = 𝟙 X) (hHωY : Hω.fY = ω)
    (hHσX : Hσ.fX = 𝟙 X) (hHσY : Hσ.fY = σ)
    (lam mu : K) (n q₀ : ℕ) (hq₀ : q₀ ≤ n)
    (hvan : ∀ q : ℕ, q ≠ q₀ →
      Subsingleton
        ↥(LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q) - lam • LinearMap.id) ⊓
          LinearMap.ker (H_dR_pullback hσ hY hY (Int.ofNat q) - mu • LinearMap.id)))
    (z : H_dR sP hP (Int.ofNat n))
    (hzω : H_dR_pullback Hω.hP hP hP (Int.ofNat n) z = lam • z)
    (hzσ : H_dR_pullback Hσ.hP hP hP (Int.ofNat n) z = mu • z) :
    (∀ (p q : ℕ) (h : p + q = n), q ≠ q₀ →
      HdRTensor.proj sX hX sY hY p q h ((H_dR_kunnethEquiv D hX hY hP n).symm z) = 0) ∧
    HdRTensor.proj sX hX sY hY (n - q₀) q₀ (by omega) ((H_dR_kunnethEquiv D hX hY hP n).symm z) ∈
      LinearMap.range (TensorProduct.map
        (LinearMap.id : H_dR sX hX (Int.ofNat (n - q₀)) →ₗ[K] H_dR sX hX (Int.ofNat (n - q₀)))
        (LinearMap.ker (H_dR_pullback hω hY hY (Int.ofNat q₀) - lam • LinearMap.id) ⊓
          LinearMap.ker (H_dR_pullback hσ hY hY (Int.ofNat q₀) - mu • LinearMap.id)).subtype) :=
  HodgeComputer.Formal.CechDeRham.kunnethPushforward_eigen.{u}.kunneth_bi_eigenspace_collapse D hX hY hP hω hσ Hω Hσ hHωX hHωY hHσX hHσY lam mu n q₀ hq₀ hvan z hzω hzσ

end FieldPushforwardAPI

theorem exists_ker_ne_zero_of_tensor_vanish {K : Type u} [Field K] {V W W' : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    (r : W →ₗ[K] W') (t : V ⊗[K] W) (ht : t ≠ 0)
    (h0 : TensorProduct.map LinearMap.id r t = 0) :
    ∃ w : W, w ≠ 0 ∧ r w = 0 :=
  HodgeComputer.Formal.CechDeRham.kunnethPushforward_eigen.{u}.exists_ker_ne_zero_of_tensor_vanish r t ht h0

end HodgeComputer.CechDeRham


