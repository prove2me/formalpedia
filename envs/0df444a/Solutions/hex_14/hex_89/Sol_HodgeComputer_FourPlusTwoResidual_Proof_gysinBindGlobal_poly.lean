-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_poly
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:03:40.340563+00:00
-- url     : https://prove2.me/submissions/a4bcbc0e-da6f-4878-913e-de1342503954

import Definitions.hex_2e.hex_1d.Def_HodgeComputerFPT_GysinBindGlobal_Core

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open FptSymbols FptNormContactMap HodgeComputer.CechDeRham FptCech FptPurityBadLocus FptPurityGlobal
open FptGysinClass FptGysinBindChart FptGysinBindP3
open scoped TensorProduct

namespace FptGysinBindGlobal

lemma zeta_cube_of_sq_add_add_one {L : Type} [CommRing L] {ζ : L}
    (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = 1 := by
  linear_combination (ζ - 1) * hζ

lemma biEigenProj_eigenvalues {L M : Type} [Field L] [CharZero L]
    [AddCommGroup M] [Module L M]
    (pω pω2 pσ : M →ₗ[L] M) {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hpω2 : pω2 = pω.comp pω)
    (hpω3 : pω.comp pω2 = LinearMap.id)
    (hpσ2 : pσ.comp pσ = LinearMap.id)
    (hcomm : pω.comp pσ = pσ.comp pω)
    (x y : M)
    (hy : y = (((2 : L)⁻¹ • (LinearMap.id - pσ)).comp
      ((3 : L)⁻¹ • (LinearMap.id + (ζ ^ 2) • pω + ζ • pω2))) x) :
    pω y = ζ • y ∧ pσ y = (-1 : L) • y := by
  subst hy
  have hζ3 : ζ ^ 3 = 1 := zeta_cube_of_sq_add_add_one hζ
  have hω_apply2 : ∀ z, pω (pω z) = pω2 z := fun z =>
    (LinearMap.congr_fun hpω2 z).symm
  have hω_apply3 : ∀ z, pω (pω2 z) = z := fun z =>
    LinearMap.congr_fun hpω3 z
  have hσ_apply2 : ∀ z, pσ (pσ z) = z := fun z =>
    LinearMap.congr_fun hpσ2 z
  have hcomm_apply : ∀ z, pω (pσ z) = pσ (pω z) := fun z =>
    LinearMap.congr_fun hcomm z
  let Pω : M →ₗ[L] M := (3 : L)⁻¹ • (LinearMap.id + (ζ ^ 2) • pω + ζ • pω2)
  let u : M := Pω x
  have huω : pω u = ζ • u := by
    dsimp only [u, Pω, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
    rw [map_smul, map_add, map_add, map_smul, map_smul, hω_apply2, hω_apply3,
      smul_comm ζ (3 : L)⁻¹]
    congr 1
    rw [smul_add, smul_add, smul_smul, smul_smul,
      show ζ * ζ ^ 2 = ζ ^ 3 by ring, hζ3, one_smul, show ζ * ζ = ζ ^ 2 by ring]
    abel
  change pω ((2 : L)⁻¹ • (u - pσ u)) = ζ • ((2 : L)⁻¹ • (u - pσ u)) ∧
    pσ ((2 : L)⁻¹ • (u - pσ u)) = (-1 : L) • ((2 : L)⁻¹ • (u - pσ u))
  constructor
  · rw [map_smul, map_sub, hcomm_apply, huω, map_smul, ← smul_sub, smul_comm]
  · rw [map_smul, map_sub, hσ_apply2, neg_one_smul, ← smul_neg, neg_sub]

lemma H_dR_pullback_congr_gen {L : Type} [CommRing L] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f g : X ⟶ Y} (hfg : f = g) (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    H_dR_pullback hf hX hY n = H_dR_pullback hg hX hY n := by
  subst hfg; rfl

lemma H_dR_pullback_congr_apply_gen {L : Type} [CommRing L] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f g : X ⟶ Y} (hfg : f = g) (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ)
    (x : H_dR sY hY n) :
    H_dR_pullback hf hX hY n x = H_dR_pullback hg hX hY n x := by
  subst hfg; rfl

lemma applyPullbackP3_congr_gen {L : Type} [CommRing L] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f g : X ⟶ Y} (hfg : f = g) (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ)
    (x : H_dR sY hY n) :
    applyPullbackP3 hf hX hY n x = applyPullbackP3 hg hX hY n x := by
  subst hfg; rfl

lemma H_dR_pullback_comp_congr_gen {L : Type} [CommRing L] {X Y Z : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sZ : Z ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (hfg : f ≫ g = k)
    (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY) (hk : k ≫ sZ = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) :
    (H_dR_pullback hf hX hY n).comp (H_dR_pullback hg hY hZ n) =
      H_dR_pullback hk hX hZ n := by
  rw [← H_dR_pullback_comp hf hg hX hY hZ n]
  exact H_dR_pullback_congr_gen hfg _ hk hX hZ n

lemma H_dR_pullback_comp_apply_gen {L : Type} [CommRing L] {X Y Z : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sZ : Z ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) (x : H_dR sZ hZ n) :
    H_dR_pullback hf hX hY n (H_dR_pullback hg hY hZ n x) =
      H_dR_pullback (show (f ≫ g) ≫ sZ = sX by rw [Category.assoc, hg, hf]) hX hZ n x := by
  have h := LinearMap.congr_fun (H_dR_pullback_comp hf hg hX hY hZ n) x
  simpa only [LinearMap.comp_apply] using h.symm

lemma kunnethPushforward_pullback_cup_eq {L : Type} [Field L] [CharZero L]
    {X Y P : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (F : KProdHom D D) (hFX : F.fX = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P))
    (tr : H_dR sY hY 6 →ₗ[L] L)
    (htr : ∀ y : H_dR sY hY 6, tr (H_dR_pullback F.hY hY hY 6 y) = tr y)
    (γ : H_dR sP hP 4) (w : H_dR sY hY 3) (c : L) (hc : c ≠ 0)
    (hw : H_dR_pullback F.hY hY hY 3 w = c • w) :
    kunnethPushforward D hX hY hP 1 6 tr
        (H_dR_cup sP hP 4 3 (H_dR_pullback F.hP hP hP 4 γ) (H_dR_pullback D.h₂ hP hY 3 w)) =
      c⁻¹ • kunnethPushforward D hX hY hP 1 6 tr
        (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w)) := by
  let pf := kunnethPushforward D hX hY hP 1 6 tr
  have htr_eq : tr.comp (H_dR_pullback F.hY hY hY (Int.ofNat 6)) = tr := LinearMap.ext htr
  have hpf_inv : ∀ z : H_dR sP hP 7, pf (H_dR_pullback F.hP hP hP 7 z) = pf z := fun z => by
    have hnat := kunnethPushforward_natural_right F hFX hX hY hY hP hP 1 6 tr z
    refine hnat.trans ?_
    change kunnethPushforward D hX hY hP 1 6 (tr.comp (H_dR_pullback F.hY hY hY (Int.ofNat 6))) z = pf z
    rw [htr_eq]
  have hpb_w : H_dR_pullback F.hP hP hP 3 (H_dR_pullback D.h₂ hP hY 3 w) =
      c • H_dR_pullback D.h₂ hP hY 3 w := by
    rw [H_dR_pullback_comp_apply_gen F.hP D.h₂ hP hP hY 3 w,
      H_dR_pullback_congr_gen F.h₂ _ (by rw [Category.assoc, F.hY, D.h₂]) hP hY 3,
      ← H_dR_pullback_comp_apply_gen D.h₂ F.hY hP hY hY 3 w, hw, map_smul]
  have hcup : H_dR_pullback F.hP hP hP 7
        (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w)) =
      c • H_dR_cup sP hP 4 3 (H_dR_pullback F.hP hP hP 4 γ) (H_dR_pullback D.h₂ hP hY 3 w) := by
    have h1 : H_dR_pullback F.hP hP hP 7 (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w)) =
        H_dR_cup sP hP 4 3 (H_dR_pullback F.hP hP hP 4 γ)
          (H_dR_pullback F.hP hP hP 3 (H_dR_pullback D.h₂ hP hY 3 w)) :=
      H_dR_pullback_cup sP F.hP hP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w)
    rw [h1, hpb_w, map_smul]
  have hpf_eq := congrArg pf hcup
  rw [hpf_inv, map_smul] at hpf_eq
  have hscaled := congrArg (c⁻¹ • ·) hpf_eq.symm
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hscaled
  exact hscaled

lemma kunnethPushforward_biEigen_cup_eq {L : Type} [Field L] [CharZero L]
    {X Y P : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP)
    (Fω Fω2 Fσ : KProdHom D D)
    (hFωX : Fω.fX = 𝟙 X) (hFω2X : Fω2.fX = 𝟙 X) (hFσX : Fσ.fX = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P))
    (tr : H_dR sY hY 6 →ₗ[L] L)
    (htrω : ∀ y : H_dR sY hY 6, tr (H_dR_pullback Fω.hY hY hY 6 y) = tr y)
    (htrω2 : ∀ y : H_dR sY hY 6, tr (H_dR_pullback Fω2.hY hY hY 6 y) = tr y)
    (htrσ : ∀ y : H_dR sY hY 6, tr (H_dR_pullback Fσ.hY hY hY 6 y) = tr y)
    {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (γ β γ_bi : H_dR sP hP 4)
    (hβ : β = (3 : L)⁻¹ • (γ + (ζ ^ 2) • applyPullbackP3 Fω.hP hP hP 4 γ +
      ζ • applyPullbackP3 Fω2.hP hP hP 4 γ))
    (hγ_bi : γ_bi = (2 : L)⁻¹ • (β - applyPullbackP3 Fσ.hP hP hP 4 β))
    (w : H_dR sY hY 3)
    (hwω : H_dR_pullback Fω.hY hY hY 3 w = (ζ ^ 2) • w)
    (hwω2 : H_dR_pullback Fω2.hY hY hY 3 w = ζ • w)
    (hwσ : H_dR_pullback Fσ.hY hY hY 3 w = -w) :
    kunnethPushforward D hX hY hP 1 6 tr
        (H_dR_cup sP hP 4 3 γ_bi (H_dR_pullback D.h₂ hP hY 3 w)) =
      kunnethPushforward D hX hY hP 1 6 tr
        (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w)) := by
  subst hγ_bi
  subst hβ
  let pω : H_dR sP hP 4 →ₗ[L] H_dR sP hP 4 := H_dR_pullback Fω.hP hP hP 4
  let pω2 : H_dR sP hP 4 →ₗ[L] H_dR sP hP 4 := H_dR_pullback Fω2.hP hP hP 4
  let pσ : H_dR sP hP 4 →ₗ[L] H_dR sP hP 4 := H_dR_pullback Fσ.hP hP hP 4
  have hζ3 : ζ ^ 3 = 1 := zeta_cube_of_sq_add_add_one hζ
  have hζ_ne : ζ ≠ 0 := fun h => by rw [h, zero_pow (by decide)] at hζ3; exact zero_ne_one hζ3
  have hζ2_ne : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hζ_ne
  have hζ_inv : ζ⁻¹ = ζ ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hζ3])
  have hζ2_inv : (ζ ^ 2)⁻¹ = ζ := inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hζ3])
  let pf := kunnethPushforward D hX hY hP 1 6 tr
  let wP := H_dR_pullback D.h₂ hP hY 3 w
  let pair : H_dR sP hP 4 →ₗ[L] H_dR sX hX 1 :=
    pf.comp ((H_dR_cup sP hP 4 3).flip wP)
  have hσ_pair : ∀ z : H_dR sP hP 4, pair (pσ z) = -pair z := fun z => by
    have h1 := kunnethPushforward_pullback_cup_eq D Fσ hFσX hX hY hP tr htrσ z w (-1 : L)
      (by norm_num) (by rw [neg_one_smul]; exact hwσ)
    change pair (pσ z) = (-1 : L)⁻¹ • pair z at h1
    rw [h1, inv_neg, inv_one, neg_one_smul]
  have hω_pair : pair (pω γ) = ζ • pair γ := by
    have h1 := kunnethPushforward_pullback_cup_eq D Fω hFωX hX hY hP tr htrω γ w (ζ ^ 2) hζ2_ne hwω
    change pair (pω γ) = (ζ ^ 2)⁻¹ • pair γ at h1
    rw [h1, hζ2_inv]
  have hω2_pair : pair (pω2 γ) = (ζ ^ 2) • pair γ := by
    have h1 := kunnethPushforward_pullback_cup_eq D Fω2 hFω2X hX hY hP tr htrω2 γ w ζ hζ_ne hwω2
    change pair (pω2 γ) = ζ⁻¹ • pair γ at h1
    rw [h1, hζ_inv]
  let β0 : H_dR sP hP 4 := (3 : L)⁻¹ • (γ + (ζ ^ 2) • pω γ + ζ • pω2 γ)
  have hβ0 : pair β0 = pair γ := by
    dsimp only [β0]
    rw [map_smul, map_add, map_add, map_smul, map_smul, hω_pair, hω2_pair,
      smul_smul, smul_smul, show ζ ^ 2 * ζ = ζ ^ 3 by ring, show ζ * ζ ^ 2 = ζ ^ 3 by ring,
      hζ3, one_smul]
    have h3 : pair γ + pair γ + pair γ = (3 : L) • pair γ := by
      rw [show (3 : L) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul]
    rw [h3, smul_smul, inv_mul_cancel₀ (by norm_num : (3 : L) ≠ 0), one_smul]
  change pair ((2 : L)⁻¹ • (β0 - pσ β0)) = pair γ
  rw [map_smul, map_sub, hσ_pair, sub_neg_eq_add, hβ0]
  have h2 : pair γ + pair γ = (2 : L) • pair γ := by
    rw [show (2 : L) = 1 + 1 by ring, add_smul, one_smul]
  rw [h2, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : L) ≠ 0), one_smul]

lemma restrict_left_kunnethPushforward_cup {L : Type} [Field L]
    {X X' Y P P' : Scheme.{0}} [X.IsSeparated] [X'.IsSeparated] [Y.IsSeparated]
    [P.IsSeparated] [P'.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sX' : X' ⟶ Spec (CommRingCat.of L)}
    {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)} {sP' : P' ⟶ Spec (CommRingCat.of L)}
    {D' : KProdData sX' sY sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hFY : F.fY = 𝟙 Y)
    (hX' : Nonempty (FinAffineCover X')) (hP' : Nonempty (FinAffineCover P'))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P))
    (tr : H_dR sY hY 6 →ₗ[L] L)
    (γ : H_dR sP hP 4) (w : H_dR sY hY 3) :
    H_dR_pullback F.hX hX' hX 1
        (kunnethPushforward D hX hY hP 1 6 tr (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w))) =
      kunnethPushforward D' hX' hY hP' 1 6 tr
        (H_dR_cup sP' hP' 4 3 (H_dR_pullback F.hP hP' hP 4 γ) (H_dR_pullback D'.h₂ hP' hY 3 w)) := by
  have hnat : H_dR_pullback F.hX hX' hX 1
        (kunnethPushforward D hX hY hP 1 6 tr (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w))) =
      kunnethPushforward D' hX' hY hP' 1 6 tr
        (H_dR_pullback F.hP hP' hP 7 (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w))) :=
    kunnethPushforward_natural_left F hFY hX' hP' hX hY hP 1 6 tr _
  rw [hnat]
  congr 1
  have h1 : H_dR_pullback F.hP hP' hP 7 (H_dR_cup sP hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w)) =
      H_dR_cup sP' hP' 4 3 (H_dR_pullback F.hP hP' hP 4 γ)
        (H_dR_pullback F.hP hP' hP 3 (H_dR_pullback D.h₂ hP hY 3 w)) :=
    H_dR_pullback_cup sP' F.hP hP' hP 4 3 γ (H_dR_pullback D.h₂ hP hY 3 w)
  rw [h1]
  congr 1
  rw [H_dR_pullback_comp_apply_gen F.hP D.h₂ hP' hP hY 3 w,
    H_dR_pullback_congr_gen F.h₂ _ (by rw [Category.assoc, F.hY, D'.h₂]) hP' hY 3,
    ← H_dR_pullback_comp_apply_gen D'.h₂ F.hY hP' hY hY 3 w,
    H_dR_pullback_congr_gen hFY F.hY (Category.id_comp sY) hY hY 3,
    H_dR_pullback_id, LinearMap.id_apply]

lemma restrict_left_biEigen_cup_eq {L : Type} [Field L] [CharZero L]
    {X X' Y P P' : Scheme.{0}} [X.IsSeparated] [X'.IsSeparated] [Y.IsSeparated]
    [P.IsSeparated] [P'.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sX' : X' ⟶ Spec (CommRingCat.of L)}
    {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)} {sP' : P' ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (D' : KProdData sX' sY sP')
    (F_U : KProdHom D' D) (hFUY : F_U.fY = 𝟙 Y)
    (Fω Fω2 Fσ : KProdHom D D)
    (hFωX : Fω.fX = 𝟙 X) (hFω2X : Fω2.fX = 𝟙 X) (hFσX : Fσ.fX = 𝟙 X)
    (hX : Nonempty (FinAffineCover X)) (hX' : Nonempty (FinAffineCover X'))
    (hY hY2 : Nonempty (FinAffineCover Y)) (hY_eq : hY = hY2)
    (hP : Nonempty (FinAffineCover P)) (hP' hP'2 : Nonempty (FinAffineCover P'))
    (trFun : H_dR sY hY 6 → L)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : L) (x : H_dR sY hY 6), trFun (c • x) = c * trFun x)
    (htrω : ∀ y : H_dR sY hY 6, trFun (applyPullbackP3 Fω.hY hY hY 6 y) = trFun y)
    (htrω2 : ∀ y : H_dR sY hY 6, trFun (applyPullbackP3 Fω2.hY hY hY 6 y) = trFun y)
    (htrσ : ∀ y : H_dR sY hY 6, trFun (applyPullbackP3 Fσ.hY hY hY 6 y) = trFun y)
    {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (γ β γ_bi : H_dR sP hP 4)
    (hβ : β = (3 : L)⁻¹ • (γ + (ζ ^ 2) • applyPullbackP3 Fω.hP hP hP 4 γ +
      ζ • applyPullbackP3 Fω2.hP hP hP 4 γ))
    (hγ_bi : γ_bi = (2 : L)⁻¹ • (β - applyPullbackP3 Fσ.hP hP hP 4 β))
    (w : H_dR sY hY2 3)
    (hwω : applyPullbackP3 Fω.hY hY2 hY2 3 w = (ζ ^ 2) • w)
    (hwω2 : applyPullbackP3 Fω2.hY hY2 hY2 3 w = ζ • w)
    (hwσ : applyPullbackP3 Fσ.hY hY2 hY2 3 w = -w)
    (γ' : H_dR sP' hP'2 4) (γ'2 : H_dR sP' hP' 4)
    (hγ'_cov : hP'2 = hP') (hγ'_val : hγ'_cov ▸ γ' = γ'2)
    (hγ' : applyPullbackP3 F_U.hP hP'2 hP 4 γ = γ')
    (z' z'' : H_dR sP' hP' 7)
    (hz' : cup43 hP' γ'2 (applyPullbackP3 D'.h₂ hP' hY2 3 w) = z')
    (hz'' : z'' = z') :
    applyPullbackP3 F_U.hX hX' hX 1
        (kunnethPushforward16 D hX hY hP trFun htr_add htr_smul
          (cup43 hP γ_bi (applyPullbackP3 D.h₂ hP hY2 3 w))) =
      kunnethPushforward D' hX' hY hP' 1 6 (mkHdRLinMap hY 6 trFun htr_add htr_smul) z'' := by
  cases hY_eq
  cases hγ'_cov
  cases hγ'_val
  let tr := mkHdRLinMap hY 6 trFun htr_add htr_smul
  have hbi := kunnethPushforward_biEigen_cup_eq D Fω Fω2 Fσ hFωX hFω2X hFσX hX hY hP
    tr htrω htrω2 htrσ hζ γ β γ_bi hβ hγ_bi w hwω hwω2 hwσ
  change H_dR_pullback F_U.hX hX' hX 1
    (kunnethPushforward D hX hY hP 1 6 tr
      (H_dR_cup sP hP 4 3 γ_bi (H_dR_pullback D.h₂ hP hY 3 w))) = _
  rw [hbi, restrict_left_kunnethPushforward_cup F_U hFUY hX' hP' hX hY hP tr γ w]
  have hγ'' : H_dR_pullback F_U.hP hP' hP 4 γ = γ' := hγ'
  have hz''' : H_dR_cup sP' hP' 4 3 γ' (H_dR_pullback D'.h₂ hP' hY 3 w) = z' := hz'
  rw [hγ'', hz''', hz'']

lemma kunnethProj13_ne_zero_of_restrict_pushforward_ne_zero {L : Type} [Field L]
    {X X' Y P : Scheme.{0}} [X.IsSeparated] [X'.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sX' : X' ⟶ Spec (CommRingCat.of L)}
    {sY : Y ⟶ Spec (CommRingCat.of L)} {sP : P ⟶ Spec (CommRingCat.of L)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX')
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hX' : Nonempty (FinAffineCover X'))
    (hY hY2 : Nonempty (FinAffineCover Y)) (hY_eq : hY = hY2) (hP : Nonempty (FinAffineCover P))
    (trFun : H_dR sY hY 6 → L)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : L) (x : H_dR sY hY 6), trFun (c • x) = c * trFun x)
    (z : H_dR sP hP 4) (w : H_dR sY hY2 3) (c : L) (hc : c ≠ 0) (u : H_dR sX' hX' 1) (hu : u ≠ 0)
    (hres : applyPullbackP3 hf hX' hX 1
      (kunnethPushforward16 D hX hY hP trFun htr_add htr_smul
        (cup43 hP z (applyPullbackP3 D.h₂ hP hY2 3 w))) = c • u) :
    kunnethProj13 D hX hY hP z ≠ 0 := by
  cases hY_eq
  have hpf_ne : kunnethPushforward D hX hY hP 1 6 (mkHdRLinMap hY 6 trFun htr_add htr_smul)
      (H_dR_cast sP hP (congrArg Int.ofNat (by omega : (1 + 3) + 3 = 1 + 6))
        (H_dR_cup sP hP (1 + 3) 3 z (H_dR_pullback D.h₂ hP hY (Int.ofNat 3) w))) ≠ 0 := by
    intro h0
    change kunnethPushforward16 D hX hY hP trFun htr_add htr_smul
        (cup43 hP z (applyPullbackP3 D.h₂ hP hY 3 w)) = 0 at h0
    change H_dR_pullback hf hX' hX 1 _ = c • u at hres
    rw [h0, map_zero] at hres
    exact hu ((smul_eq_zero.mp hres.symm).resolve_left hc)
  exact HdRTensor_proj_ne_zero_of_kunnethPushforward_cup_pullback_ne_zero
    D hX hY hP 1 3 3 6 rfl (mkHdRLinMap hY 6 trFun htr_add htr_smul) z w hpf_ne

lemma tensor_map_prod_eq_zero {L V W₁ W₂ : Type} [Field L]
    [AddCommGroup V] [Module L V] [AddCommGroup W₁] [Module L W₁]
    [AddCommGroup W₂] [Module L W₂] {W : Type} [AddCommGroup W] [Module L W]
    (f : W →ₗ[L] W₁) (g : W →ₗ[L] W₂) (t : V ⊗[L] W)
    (hf : TensorProduct.map LinearMap.id f t = 0)
    (hg : TensorProduct.map LinearMap.id g t = 0) :
    TensorProduct.map (LinearMap.id : V →ₗ[L] V) (f.prod g) t = 0 := by
  let e : V ⊗[L] (W₁ × W₂) →ₗ[L] (V ⊗[L] W₁) × (V ⊗[L] W₂) :=
    (TensorProduct.map LinearMap.id (LinearMap.fst L W₁ W₂)).prod
      (TensorProduct.map LinearMap.id (LinearMap.snd L W₁ W₂))
  let e_inv : (V ⊗[L] W₁) × (V ⊗[L] W₂) →ₗ[L] V ⊗[L] (W₁ × W₂) :=
    (TensorProduct.map LinearMap.id (LinearMap.inl L W₁ W₂)).coprod
      (TensorProduct.map LinearMap.id (LinearMap.inr L W₁ W₂))
  have hleft : ∀ x : V ⊗[L] (W₁ × W₂), e_inv (e x) = x := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul v p =>
      change (v ⊗ₜ[L] (p.1, (0 : W₂))) + (v ⊗ₜ[L] ((0 : W₁), p.2)) = v ⊗ₜ[L] p
      rw [← TensorProduct.tmul_add]
      congr 1
      ext <;> simp
    | add x₁ x₂ h1 h2 => rw [map_add, map_add, h1, h2]
  have he_map : ∀ x : V ⊗[L] W, e (TensorProduct.map (LinearMap.id : V →ₗ[L] V) (f.prod g) x) =
      (TensorProduct.map LinearMap.id f x, TensorProduct.map LinearMap.id g x) := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul v w => rfl
    | add x₁ x₂ h1 h2 =>
      rw [map_add, map_add, map_add, map_add, h1, h2]; rfl
  rw [← hleft (TensorProduct.map (LinearMap.id : V →ₗ[L] V) (f.prod g) t), he_map t, hf, hg]
  exact map_zero e_inv

lemma exists_nonzero_biEigen_ker_of_proj_ne_zero {L : Type} [Field L]
    {X Y P Y₀ P₀ : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    [Y₀.IsSeparated] [P₀.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    {sY₀ : Y₀ ⟶ Spec (CommRingCat.of L)} {sP₀ : P₀ ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (D₀ : KProdData sX sY₀ sP₀)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (hY₀ : Nonempty (FinAffineCover Y₀))
    (hP₀ : Nonempty (FinAffineCover P₀))
    (Hω Hσ : KProdHom D D) (F_res : KProdHom D₀ D)
    (hHωX : Hω.fX = 𝟙 X) (hHσX : Hσ.fX = 𝟙 X) (hFresX : F_res.fX = 𝟙 X)
    (lam mu : L) (p q : ℕ) (z : H_dR sP hP (Int.ofNat (p + q)))
    (hzω : H_dR_pullback Hω.hP hP hP (Int.ofNat (p + q)) z = lam • z)
    (hzσ : H_dR_pullback Hσ.hP hP hP (Int.ofNat (p + q)) z = mu • z)
    (hz0 : H_dR_pullback F_res.hP hP₀ hP (Int.ofNat (p + q)) z = 0)
    (hne : HdRTensor.proj sX hX sY hY p q rfl
      ((H_dR_kunnethEquiv D hX hY hP (p + q)).symm z) ≠ 0) :
    ∃ w : H_dR sY hY (Int.ofNat q),
      w ≠ 0 ∧
      H_dR_pullback Hω.hY hY hY (Int.ofNat q) w = lam • w ∧
      H_dR_pullback Hσ.hY hY hY (Int.ofNat q) w = mu • w ∧
      H_dR_pullback F_res.hY hY₀ hY (Int.ofNat q) w = 0 := by
  let t := (H_dR_kunnethEquiv D hX hY hP (p + q)).symm z
  have hzeq : z = H_dR_kunnethMap D hX hY hP (p + q) t :=
    ((H_dR_kunnethEquiv D hX hY hP (p + q)).apply_symm_apply z).symm
  have hcomp_eq : ∀ {Y' P' : Scheme.{0}} [Y'.IsSeparated] [P'.IsSeparated]
      {sY' : Y' ⟶ Spec (CommRingCat.of L)} {sP' : P' ⟶ Spec (CommRingCat.of L)}
      (D' : KProdData sX sY' sP') (hY' : Nonempty (FinAffineCover Y'))
      (hP' : Nonempty (FinAffineCover P'))
      (F : KProdHom D' D) (_ : F.fX = 𝟙 X) (t' : HdRTensor sX hX sY' hY' (p + q)),
      H_dR_pullback F.hP hP' hP (Int.ofNat (p + q)) z = H_dR_kunnethMap D' hX hY' hP' (p + q) t' →
      TensorProduct.map LinearMap.id (H_dR_pullback F.hY hY' hY (Int.ofNat q)) (t p q ⟨rfl⟩) =
        t' p q ⟨rfl⟩ := by
    intro Y' P' _ _ sY' sP' D' hY' hP' F hFX' t' hEq
    have hnat := H_dR_kunnethMap_natural_apply F hX hY' hP' hX hY hP (p + q) t
    rw [← hzeq, hEq] at hnat
    have ht_eq := (H_dR_kunnethMap_bijective D' hX hY' hP' (p + q)).1 hnat
    have hpt := congrFun (congrFun (congrFun ht_eq p) q) ⟨rfl⟩
    have hXid : H_dR_pullback F.hX hX hX (Int.ofNat p) = LinearMap.id := by
      rw [H_dR_pullback_congr_gen hFX' F.hX (Category.id_comp sX) hX hX (Int.ofNat p), H_dR_pullback_id]
    rw [hXid] at hpt
    exact hpt.symm
  have hω_t : TensorProduct.map (LinearMap.id : H_dR sX hX (Int.ofNat p) →ₗ[L] _)
      (H_dR_pullback Hω.hY hY hY (Int.ofNat q) - lam • LinearMap.id) (t p q ⟨rfl⟩) = 0 := by
    have h1 := hcomp_eq D hY hP Hω hHωX (lam • t) (by rw [hzω, map_smul, ← hzeq])
    have hsub : TensorProduct.map (LinearMap.id : H_dR sX hX (Int.ofNat p) →ₗ[L] _)
        (H_dR_pullback Hω.hY hY hY (Int.ofNat q) - lam • LinearMap.id) =
        TensorProduct.map LinearMap.id (H_dR_pullback Hω.hY hY hY (Int.ofNat q)) -
          lam • LinearMap.id :=
      TensorProduct.ext' fun v w => by
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, TensorProduct.tmul_sub, TensorProduct.tmul_smul]
    rw [hsub, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, h1]
    exact sub_self _
  have hσ_t : TensorProduct.map (LinearMap.id : H_dR sX hX (Int.ofNat p) →ₗ[L] _)
      (H_dR_pullback Hσ.hY hY hY (Int.ofNat q) - mu • LinearMap.id) (t p q ⟨rfl⟩) = 0 := by
    have h1 := hcomp_eq D hY hP Hσ hHσX (mu • t) (by rw [hzσ, map_smul, ← hzeq])
    have hsub : TensorProduct.map (LinearMap.id : H_dR sX hX (Int.ofNat p) →ₗ[L] _)
        (H_dR_pullback Hσ.hY hY hY (Int.ofNat q) - mu • LinearMap.id) =
        TensorProduct.map LinearMap.id (H_dR_pullback Hσ.hY hY hY (Int.ofNat q)) -
          mu • LinearMap.id :=
      TensorProduct.ext' fun v w => by
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, TensorProduct.tmul_sub, TensorProduct.tmul_smul]
    rw [hsub, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, h1]
    exact sub_self _
  have hres_t : TensorProduct.map (LinearMap.id : H_dR sX hX (Int.ofNat p) →ₗ[L] _)
      (H_dR_pullback F_res.hY hY₀ hY (Int.ofNat q)) (t p q ⟨rfl⟩) = 0 :=
    hcomp_eq D₀ hY₀ hP₀ F_res hFresX 0 (by rw [hz0, map_zero])
  let r := (H_dR_pullback Hω.hY hY hY (Int.ofNat q) - lam • LinearMap.id).prod
    ((H_dR_pullback Hσ.hY hY hY (Int.ofNat q) - mu • LinearMap.id).prod
      (H_dR_pullback F_res.hY hY₀ hY (Int.ofNat q)))
  have hr0 : TensorProduct.map (LinearMap.id : H_dR sX hX (Int.ofNat p) →ₗ[L] _) r (t p q ⟨rfl⟩) = 0 :=
    tensor_map_prod_eq_zero _ _ (t p q ⟨rfl⟩) hω_t (tensor_map_prod_eq_zero _ _ (t p q ⟨rfl⟩) hσ_t hres_t)
  obtain ⟨w, hw_ne, hw_r⟩ := exists_ker_ne_zero_of_tensor_vanish r (t p q ⟨rfl⟩) hne hr0
  have h1 : H_dR_pullback Hω.hY hY hY (Int.ofNat q) w - lam • w = 0 := congrArg Prod.fst hw_r
  have h2 : H_dR_pullback Hσ.hY hY hY (Int.ofNat q) w - mu • w = 0 := congrArg (Prod.fst ∘ Prod.snd) hw_r
  have h3 : H_dR_pullback F_res.hY hY₀ hY (Int.ofNat q) w = 0 := congrArg (Prod.snd ∘ Prod.snd) hw_r
  exact ⟨w, hw_ne, sub_eq_zero.mp h1, sub_eq_zero.mp h2, h3⟩

lemma exists_nonzero_biEigen_ker_of_kunnethProj13_ne_zero {L : Type} [Field L]
    {X Y P Y₀ P₀ : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    [Y₀.IsSeparated] [P₀.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sP : P ⟶ Spec (CommRingCat.of L)}
    {sY₀ : Y₀ ⟶ Spec (CommRingCat.of L)} {sP₀ : P₀ ⟶ Spec (CommRingCat.of L)}
    (D : KProdData sX sY sP) (D₀ : KProdData sX sY₀ sP₀)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (hY₀ : Nonempty (FinAffineCover Y₀))
    (hP₀ : Nonempty (FinAffineCover P₀))
    (Hω Hσ : KProdHom D D) (F_res : KProdHom D₀ D)
    (hHωX : Hω.fX = 𝟙 X) (hHσX : Hσ.fX = 𝟙 X) (hFresX : F_res.fX = 𝟙 X)
    (lam : L) (z : H_dR sP hP 4)
    (hzω : applyPullbackP3 Hω.hP hP hP 4 z = lam • z)
    (hzσ : applyPullbackP3 Hσ.hP hP hP 4 z = (-1 : L) • z)
    (hz0 : applyPullbackP3 F_res.hP hP₀ hP 4 z = 0)
    (hne : kunnethProj13 D hX hY hP z ≠ 0) :
    ∃ w : H_dR sY hY 3,
      w ≠ 0 ∧
      applyPullbackP3 Hω.hY hY hY 3 w = lam • w ∧
      applyPullbackP3 Hσ.hY hY hY 3 w = -w ∧
      applyPullbackP3 F_res.hY hY₀ hY 3 w = 0 := by
  obtain ⟨w, hw_ne, hwω, hwσ, hw0⟩ := exists_nonzero_biEigen_ker_of_proj_ne_zero D D₀ hX hY hP hY₀ hP₀
    Hω Hσ F_res hHωX hHσX hFresX lam (-1 : L) 1 3 z hzω hzσ hz0 hne
  exact ⟨w, hw_ne, hwω, by rw [neg_one_smul] at hwσ; exact hwσ, hw0⟩

end FptGysinBindGlobal

end

theorem solution :
    FptGysinBindGlobal.GysinBindGlobalPolyBundle where
  biEigenProj_eigenvalues := FptGysinBindGlobal.biEigenProj_eigenvalues
  H_dR_pullback_congr_gen := FptGysinBindGlobal.H_dR_pullback_congr_gen
  applyPullbackP3_congr_gen := FptGysinBindGlobal.applyPullbackP3_congr_gen
  H_dR_pullback_comp_congr_gen := FptGysinBindGlobal.H_dR_pullback_comp_congr_gen
  H_dR_pullback_comp_apply_gen := FptGysinBindGlobal.H_dR_pullback_comp_apply_gen
  restrict_left_biEigen_cup_eq := FptGysinBindGlobal.restrict_left_biEigen_cup_eq
  kunnethProj13_ne_zero_of_restrict_pushforward_ne_zero := FptGysinBindGlobal.kunnethProj13_ne_zero_of_restrict_pushforward_ne_zero
  exists_nonzero_biEigen_ker_of_kunnethProj13_ne_zero := FptGysinBindGlobal.exists_nonzero_biEigen_ker_of_kunnethProj13_ne_zero
