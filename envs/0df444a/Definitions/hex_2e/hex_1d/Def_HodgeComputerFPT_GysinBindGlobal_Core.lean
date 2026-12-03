-- Prove2me | Definitions.hex_2e.hex_1d.Def_HodgeComputerFPT_GysinBindGlobal_Core
-- name    : HodgeComputerFPT_GysinBindGlobal_Core
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:03:05.410187+00:00
-- url     : https://prove2.me/theorems/2e1deabd-f4fc-5d0d-b3ea-a0555e4038ef
-- title:
--   HodgeComputer definitions: GysinBindGlobal Core
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindGlobal_Core` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindGlobal.lean

import Definitions.hex_77.hex_5f.Def_HodgeComputerFPT_PurityGlobalAPI
import Definitions.hex_66.hex_74.Def_HodgeComputerFPT_GysinBindP3API

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open FptSymbols FptNormContactMap HodgeComputer.CechDeRham FptCech FptPurityBadLocus FptPurityGlobal
open FptGysinClass FptGysinBindChart FptGysinBindP3
open scoped TensorProduct

namespace FptGysinBindGlobal

def cup43 {L : Type} [CommRing L] {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} (hX : Nonempty (FinAffineCover X))
    (x : H_dR sX hX 4) (y : H_dR sX hX 3) : H_dR sX hX 7 :=
  H_dR_cup sX hX 4 3 x y

/-- Degree-`7 → 1` Künneth fiber pushforward wrapper over an explicit functional on `H⁶`. -/
def kunnethPushforward16 {L : Type} [Field L] {X Y P : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (trFun : H_dR sY hY 6 → L)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : L) (x : H_dR sY hY 6), trFun (c • x) = c * trFun x)
    (z : H_dR sP hP 7) : H_dR sX hX 1 :=
  kunnethPushforward D hX hY hP 1 6 (mkHdRLinMap hY 6 trFun htr_add htr_smul) z

/-- Degree-`(1, 3)` Künneth component projection from `H⁴(P)` to `H¹(X) ⊗_L H³(Y)`. -/
def kunnethProj13 {L : Type} [Field L] {X Y P : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (z : H_dR sP hP 4) : H_dR sX hX 1 ⊗[L] H_dR sY hY 3 :=
  HdRTensor.proj sX hX sY hY 1 3 rfl ((H_dR_kunnethEquiv D hX hY hP 4).symm z)

abbrev KProdHom.ofRestrictRight {L : Type} [CommRing L] {X Y P : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (W : Y.Opens) :
    KProdHom (D.restrictRight W) D where
  fX := 𝟙 X
  fY := W.ι
  fP := (D.π₂ ⁻¹ᵁ W).ι
  hX := Category.id_comp sX
  hY := rfl
  hP := rfl
  h₁ := (Category.comp_id _).symm
  h₂ := by
    rw [KProdData.restrictRight_π₂]
    exact (morphismRestrict_ι D.π₂ W).symm

def prodIdKProdHom (f : T_K ⟶ T_K) (hf : f ≫ sTK = sTK) :
    KProdHom prodDataCxTK prodDataCxTK where
  fX := 𝟙 curveC
  fY := f
  fP := prodIdMap f hf
  hX := Category.id_comp sC
  hY := hf
  hP := prodIdMap_comp_sCxTK f hf
  h₁ := by
    dsimp only [prodIdMap, prodDataCxTK]
    exact pullback.lift_fst _ _ _
  h₂ := prodIdMap_comp_π₂ f hf

/-- Product morphism `id_C × ω_T` on `C ×_K T_K`. -/
def idOmegaCxTKProdHom : KProdHom prodDataCxTK prodDataCxTK :=
  prodIdKProdHom omegaTK omegaTK_comp_sTK

/-- Product morphism `id_C × ω_T²` on `C ×_K T_K`. -/
def idOmega2CxTKProdHom : KProdHom prodDataCxTK prodDataCxTK :=
  prodIdKProdHom (omegaTK ≫ omegaTK) (by rw [Category.assoc, omegaTK_comp_sTK, omegaTK_comp_sTK])

/-- Product morphism `id_C × σ_T` on `C ×_K T_K`. -/
def idSigmaCxTKProdHom : KProdHom prodDataCxTK prodDataCxTK :=
  prodIdKProdHom sigmaTK sigmaTK_comp_sTK

def restrictU1ProdHom : KProdHom prodDataU1xTK prodDataCxTK where
  fX := curveU1.ι
  fY := 𝟙 T_K
  fP := U1_x_TK_open.ι
  hX := rfl
  hY := Category.id_comp sTK
  hP := sU1xTK_eq
  h₁ := by
    change U1_x_TK_open.ι ≫ prodDataCxTK.π₁ =
      (prodDataCxTK.restrictLeft curveU1).π₁ ≫ curveU1.ι
    rw [KProdData.restrictLeft_π₁]
    exact (morphismRestrict_ι prodDataCxTK.π₁ curveU1).symm
  h₂ := (Category.comp_id _).symm

/-- Open-immersion product morphism `C ×_K A₀ ↪ C ×_K T_K`. -/
def restrictA0ProdHom : KProdHom (prodDataCxTK.restrictRight A0_open) prodDataCxTK :=
  KProdHom.ofRestrictRight prodDataCxTK A0_open

structure GysinBindGlobalPurityBundle : Prop where
  hTK_purity :
    ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)

structure GysinBindGlobalPolyBundle : Prop where
  biEigenProj_eigenvalues :
    ∀ {L M : Type} [Field L] [CharZero L]
      [AddCommGroup M] [Module L M]
      (pω pω2 pσ : M →ₗ[L] M) {ζ : L}, ζ ^ 2 + ζ + 1 = 0 →
      pω2 = pω.comp pω →
      pω.comp pω2 = LinearMap.id →
      pσ.comp pσ = LinearMap.id →
      pω.comp pσ = pσ.comp pω →
      ∀ (x y : M),
      y = (((2 : L)⁻¹ • (LinearMap.id - pσ)).comp
        ((3 : L)⁻¹ • (LinearMap.id + (ζ ^ 2) • pω + ζ • pω2))) x →
      pω y = ζ • y ∧ pσ y = (-1 : L) • y
  H_dR_pullback_congr_gen :
    ∀ {L : Type} [CommRing L] {X Y : Scheme.{0}}
      [X.IsSeparated] [Y.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
      {f g : X ⟶ Y}, f = g → ∀ (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
      (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ),
      H_dR_pullback hf hX hY n = H_dR_pullback hg hX hY n
  applyPullbackP3_congr_gen :
    ∀ {L : Type} [CommRing L] {X Y : Scheme.{0}}
      [X.IsSeparated] [Y.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
      {f g : X ⟶ Y}, f = g → ∀ (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
      (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ)
      (x : H_dR sY hY n),
      applyPullbackP3 hf hX hY n x = applyPullbackP3 hg hX hY n x
  H_dR_pullback_comp_congr_gen :
    ∀ {L : Type} [CommRing L] {X Y Z : Scheme.{0}}
      [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
      {sZ : Z ⟶ Spec (CommRingCat.of L)}
      {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}, f ≫ g = k →
      ∀ (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY) (hk : k ≫ sZ = sX)
      (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
      (hZ : Nonempty (FinAffineCover Z)) (n : ℤ),
      (H_dR_pullback hf hX hY n).comp (H_dR_pullback hg hY hZ n) =
        H_dR_pullback hk hX hZ n
  H_dR_pullback_comp_apply_gen :
    ∀ {L : Type} [CommRing L] {X Y Z : Scheme.{0}}
      [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
      {sZ : Z ⟶ Spec (CommRingCat.of L)}
      {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
      (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
      (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) (x : H_dR sZ hZ n),
      H_dR_pullback hf hX hY n (H_dR_pullback hg hY hZ n x) =
        H_dR_pullback (show (f ≫ g) ≫ sZ = sX by rw [Category.assoc, hg, hf]) hX hZ n x
  restrict_left_biEigen_cup_eq :
    ∀ {L : Type} [Field L] [CharZero L]
      {X X' Y P P' : Scheme.{0}} [X.IsSeparated] [X'.IsSeparated] [Y.IsSeparated]
      [P.IsSeparated] [P'.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of L)} {sX' : X' ⟶ Spec (CommRingCat.of L)}
      {sY : Y ⟶ Spec (CommRingCat.of L)}
      {sP : P ⟶ Spec (CommRingCat.of L)} {sP' : P' ⟶ Spec (CommRingCat.of L)}
      (D : KProdData sX sY sP) (D' : KProdData sX' sY sP')
      (F_U : KProdHom D' D), F_U.fY = 𝟙 Y →
      ∀ (Fω Fω2 Fσ : KProdHom D D),
      Fω.fX = 𝟙 X → Fω2.fX = 𝟙 X → Fσ.fX = 𝟙 X →
      ∀ (hX : Nonempty (FinAffineCover X)) (hX' : Nonempty (FinAffineCover X'))
      (hY hY2 : Nonempty (FinAffineCover Y)), hY = hY2 →
      ∀ (hP : Nonempty (FinAffineCover P)) (hP' hP'2 : Nonempty (FinAffineCover P'))
      (trFun : H_dR sY hY 6 → L)
      (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
      (htr_smul : ∀ (c : L) (x : H_dR sY hY 6), trFun (c • x) = c * trFun x),
      (∀ y : H_dR sY hY 6, trFun (applyPullbackP3 Fω.hY hY hY 6 y) = trFun y) →
      (∀ y : H_dR sY hY 6, trFun (applyPullbackP3 Fω2.hY hY hY 6 y) = trFun y) →
      (∀ y : H_dR sY hY 6, trFun (applyPullbackP3 Fσ.hY hY hY 6 y) = trFun y) →
      ∀ {ζ : L}, ζ ^ 2 + ζ + 1 = 0 →
      ∀ (γ β γ_bi : H_dR sP hP 4),
      β = (3 : L)⁻¹ • (γ + (ζ ^ 2) • applyPullbackP3 Fω.hP hP hP 4 γ +
        ζ • applyPullbackP3 Fω2.hP hP hP 4 γ) →
      γ_bi = (2 : L)⁻¹ • (β - applyPullbackP3 Fσ.hP hP hP 4 β) →
      ∀ (w : H_dR sY hY2 3),
      applyPullbackP3 Fω.hY hY2 hY2 3 w = (ζ ^ 2) • w →
      applyPullbackP3 Fω2.hY hY2 hY2 3 w = ζ • w →
      applyPullbackP3 Fσ.hY hY2 hY2 3 w = -w →
      ∀ (γ' : H_dR sP' hP'2 4) (γ'2 : H_dR sP' hP' 4)
      (hγ'_cov : hP'2 = hP'), hγ'_cov ▸ γ' = γ'2 →
      applyPullbackP3 F_U.hP hP'2 hP 4 γ = γ' →
      ∀ (z' z'' : H_dR sP' hP' 7),
      cup43 hP' γ'2 (applyPullbackP3 D'.h₂ hP' hY2 3 w) = z' →
      z'' = z' →
      applyPullbackP3 F_U.hX hX' hX 1
          (kunnethPushforward16 D hX hY hP trFun htr_add htr_smul
            (cup43 hP γ_bi (applyPullbackP3 D.h₂ hP hY2 3 w))) =
        kunnethPushforward D' hX' hY hP' 1 6 (mkHdRLinMap hY 6 trFun htr_add htr_smul) z''
  kunnethProj13_ne_zero_of_restrict_pushforward_ne_zero :
    ∀ {L : Type} [Field L]
      {X X' Y P : Scheme.{0}} [X.IsSeparated] [X'.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of L)} {sX' : X' ⟶ Spec (CommRingCat.of L)}
      {sY : Y ⟶ Spec (CommRingCat.of L)} {sP : P ⟶ Spec (CommRingCat.of L)}
      {f : X' ⟶ X} (hf : f ≫ sX = sX')
      (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
      (hX' : Nonempty (FinAffineCover X'))
      (hY hY2 : Nonempty (FinAffineCover Y)), hY = hY2 → ∀ (hP : Nonempty (FinAffineCover P))
      (trFun : H_dR sY hY 6 → L)
      (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
      (htr_smul : ∀ (c : L) (x : H_dR sY hY 6), trFun (c • x) = c * trFun x)
      (z : H_dR sP hP 4) (w : H_dR sY hY2 3) (c : L), c ≠ 0 →
      ∀ (u : H_dR sX' hX' 1), u ≠ 0 →
      applyPullbackP3 hf hX' hX 1
        (kunnethPushforward16 D hX hY hP trFun htr_add htr_smul
          (cup43 hP z (applyPullbackP3 D.h₂ hP hY2 3 w))) = c • u →
      kunnethProj13 D hX hY hP z ≠ 0
  exists_nonzero_biEigen_ker_of_kunnethProj13_ne_zero :
    ∀ {L : Type} [Field L]
      {X Y P Y₀ P₀ : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
      [Y₀.IsSeparated] [P₀.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
      {sP : P ⟶ Spec (CommRingCat.of L)}
      {sY₀ : Y₀ ⟶ Spec (CommRingCat.of L)} {sP₀ : P₀ ⟶ Spec (CommRingCat.of L)}
      (D : KProdData sX sY sP) (D₀ : KProdData sX sY₀ sP₀)
      (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
      (hP : Nonempty (FinAffineCover P)) (hY₀ : Nonempty (FinAffineCover Y₀))
      (hP₀ : Nonempty (FinAffineCover P₀))
      (Hω Hσ : KProdHom D D) (F_res : KProdHom D₀ D),
      Hω.fX = 𝟙 X → Hσ.fX = 𝟙 X → F_res.fX = 𝟙 X →
      ∀ (lam : L) (z : H_dR sP hP 4),
      applyPullbackP3 Hω.hP hP hP 4 z = lam • z →
      applyPullbackP3 Hσ.hP hP hP 4 z = (-1 : L) • z →
      applyPullbackP3 F_res.hP hP₀ hP 4 z = 0 →
      kunnethProj13 D hX hY hP z ≠ 0 →
      ∃ w : H_dR sY hY 3,
        w ≠ 0 ∧
        applyPullbackP3 Hω.hY hY hY 3 w = lam • w ∧
        applyPullbackP3 Hσ.hY hY hY 3 w = -w ∧
        applyPullbackP3 F_res.hY hY₀ hY 3 w = 0

end FptGysinBindGlobal


