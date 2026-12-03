-- Prove2me | Definitions.hex_31.hex_65.Def_HodgeComputerFPT_DerivedBridge_Trace
-- name    : HodgeComputerFPT_DerivedBridge_Trace
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:02:39.982501+00:00
-- url     : https://prove2.me/theorems/3165ebc4-d58a-50ec-a179-109d1921d7b2
-- title:
--   HodgeComputer definitions: DerivedBridge Trace
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_DerivedBridge_Trace` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptDerivedBridge.lean

import Definitions.hex_31.hex_de.Def_HodgeComputerFPT_DerivedBridge_Base
import Definitions.hex_b1.hex_30.Def_HodgeComputerFPT_DerivedBridge_HC
import Definitions.hex_60.hex_71.Def_HodgeComputerFPT_GysinClass_Charts

set_option autoImplicit false

noncomputable section

namespace FptDerivedBridge

open AlgebraicGeometry CategoryTheory Limits
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap HodgeComputer.CechDeRham
open FptGysinClass FptCechOmegaLift

section CohomologyTrace

lemma pullback_comp_apply_bridge {L : Type} [CommRing L] {X Y Z : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sZ : Z ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (hfg : f ≫ g = k)
    (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY) (hk : k ≫ sZ = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) (x : H_dR sZ hZ n) :
    H_dR_pullback hf hX hY n (H_dR_pullback hg hY hZ n x) =
      H_dR_pullback hk hX hZ n x := by
  have h1 := LinearMap.congr_fun (H_dR_pullback_comp hf hg hX hY hZ n) x
  have hcongr : ∀ {a b : X ⟶ Z} (hab : a = b) (hsa : a ≫ sZ = sX) (hsb : b ≫ sZ = sX),
      H_dR_pullback hsa hX hZ n x = H_dR_pullback hsb hX hZ n x := by
    intro a b hab; subst hab; intro _ _; rfl
  exact h1.symm.trans (hcongr hfg _ hk)

lemma pullback_iso_ne_zero {L : Type} [CommRing L] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ X} (hfg : f ≫ g = 𝟙 X)
    (hf : f ≫ sY = sX) (hg : g ≫ sX = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) {w : H_dR sX hX n} (hw : w ≠ 0) :
    H_dR_pullback hg hY hX n w ≠ 0 := by
  intro h0
  have h1 := pullback_comp_apply_bridge hfg hf hg (Category.id_comp sX) hX hY hX n w
  rw [h0, map_zero, H_dR_pullback_id, LinearMap.id_apply] at h1
  exact hw h1.symm

lemma pullbackSwitch_add {L : Type} {c1 c2 : CommRing L} (hc : c1 = c2)
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (@CommRingCat.of L c1)} {sY : Y ⟶ Spec (@CommRingCat.of L c2)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (y₁ y₂ : @H_dR L c2 Y sY hY n) :
    pullbackSwitch hc hf hX hY n (addHC (c := c2) y₁ y₂) =
      addHC (c := c1) (pullbackSwitch hc hf hX hY n y₁) (pullbackSwitch hc hf hX hY n y₂) := by
  subst hc
  let _ : CommRing L := c1
  exact map_add _ y₁ y₂

lemma pullbackSwitch_smul {L : Type} {c1 c2 : CommRing L} (hc : c1 = c2)
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (@CommRingCat.of L c1)} {sY : Y ⟶ Spec (@CommRingCat.of L c2)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (a : L) (y : @H_dR L c2 Y sY hY n) :
    pullbackSwitch hc hf hX hY n (smulHC (c := c2) a y) =
      smulHC (c := c1) a (pullbackSwitch hc hf hX hY n y) := by
  subst hc
  let _ : CommRing L := c1
  exact map_smul _ a y

lemma trFun_pullbackSwitch_invar {L : Type} {c1 c2 : CommRing L} (hc : c1 = c2)
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (@CommRingCat.of L c1)} {sY : Y ⟶ Spec (@CommRingCat.of L c2)}
    {iso : X ⟶ Y} {eX : X ⟶ X} {eY : Y ⟶ Y}
    (hsq : iso ≫ eY = eX ≫ iso)
    (hiso : iso ≫ sY = sX ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (heX : eX ≫ sX = sX) (heY : eY ≫ sY = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ)
    (trX : @H_dR L c1 X sX hX n → L)
    (hInvar : ∀ x, trX (applyPullbackC (c := c1) heX hX hX n x) = trX x)
    (y : @H_dR L c2 Y sY hY n) :
    trX (pullbackSwitch hc hiso hX hY n (applyPullbackC (c := c2) heY hY hY n y)) =
      trX (pullbackSwitch hc hiso hX hY n y) := by
  subst hc
  let _ : CommRing L := c1
  have hiso' : iso ≫ sY = sX := by simpa using hiso
  change trX (H_dR_pullback hiso' hX hY n (H_dR_pullback heY hY hY n y)) =
    trX (H_dR_pullback hiso' hX hY n y)
  have h1 := LinearMap.congr_fun (H_dR_pullback_comp hiso' heY hX hY hY n) y
  have h2 := LinearMap.congr_fun (H_dR_pullback_comp heX hiso' hX hX hY n) y
  have hcongr : ∀ {a b : X ⟶ Y} (hab : a = b) (ha : a ≫ sY = sX) (hb : b ≫ sY = sX),
      H_dR_pullback ha hX hY n y = H_dR_pullback hb hX hY n y := by
    intro a b hab; subst hab; intro _ _; rfl
  have hsq_ap : H_dR_pullback hiso' hX hY n (H_dR_pullback heY hY hY n y) =
      H_dR_pullback heX hX hX n (H_dR_pullback hiso' hX hY n y) :=
    h1.symm.trans ((hcongr hsq _ _).trans h2)
  rw [hsq_ap]
  exact hInvar _

lemma trFun_pullbackSwitch_comp_cov {L : Type} {c1 c2 : CommRing L} (hc : c1 = c2)
    {X Y Z : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (@CommRingCat.of L c1)} {sY : Y ⟶ Spec (@CommRingCat.of L c2)}
    {sZ1 : Z ⟶ Spec (@CommRingCat.of L c1)} {sZ2 : Z ⟶ Spec (@CommRingCat.of L c2)}
    (hsZ : sZ2 = sZ1 ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (hfg : f ≫ g = k)
    (hf : f ≫ sY = sX ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hg : g ≫ sZ2 = sY) (hk : k ≫ sZ1 = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ1 hZ2 : Nonempty (FinAffineCover Z)) (hZ_eq : hZ2 = hZ1) (n : ℤ)
    (trX : @H_dR L c1 X sX hX n → L) (x : @H_dR L c2 Z sZ2 hZ2 n) :
    trX (pullbackSwitch hc hf hX hY n (applyPullbackC (c := c2) hg hY hZ2 n x)) =
      trX (applyPullbackC (c := c1) hk hX hZ1 n (castH_dR hc hsZ hZ_eq n x)) := by
  subst hc
  subst hZ_eq
  have hsZ' : sZ2 = sZ1 := by simpa using hsZ
  subst hsZ'
  let _ : CommRing L := c1
  have hf' : f ≫ sY = sX := by simpa using hf
  change trX (H_dR_pullback hf' hX hY n (H_dR_pullback hg hY hZ2 n x)) =
    trX (H_dR_pullback hk hX hZ2 n x)
  rw [pullback_comp_apply_bridge hfg hf' hg hk hX hY hZ2 n x]

structure CommRingBox (L : Type) where
  ring : CommRing L

private lemma pullback_square_bridge {R : Type} [CommRing R]
    {E F G M : Scheme.{0}} [E.IsSeparated] [F.IsSeparated] [G.IsSeparated] [M.IsSeparated]
    {sE : E ⟶ Spec (CommRingCat.of R)} {sF : F ⟶ Spec (CommRingCat.of R)}
    {sG : G ⟶ Spec (CommRingCat.of R)} {sM : M ⟶ Spec (CommRingCat.of R)}
    {f₁ : E ⟶ F} {g₁ : F ⟶ M} {f₂ : E ⟶ G} {g₂ : G ⟶ M}
    (heq : f₁ ≫ g₁ = f₂ ≫ g₂) (hf₁ : f₁ ≫ sF = sE) (hg₁ : g₁ ≫ sM = sF)
    (hf₂ : f₂ ≫ sG = sE) (hg₂ : g₂ ≫ sM = sG)
    (hE : Nonempty (FinAffineCover E)) (hF : Nonempty (FinAffineCover F))
    (hG : Nonempty (FinAffineCover G)) (hM : Nonempty (FinAffineCover M))
    (n : ℤ) (v : H_dR sM hM n) :
    H_dR_pullback hf₁ hE hF n (H_dR_pullback hg₁ hF hM n v) =
      H_dR_pullback hf₂ hE hG n (H_dR_pullback hg₂ hG hM n v) := by
  have hcomp_s : (f₁ ≫ g₁) ≫ sM = sE := by rw [Category.assoc, hg₁, hf₁]
  exact (pullback_comp_apply_bridge rfl hf₁ hg₁ hcomp_s hE hF hM n v).trans
    (pullback_comp_apply_bridge heq.symm hf₂ hg₂ hcomp_s hE hG hM n v).symm

private lemma transport_biEigen_res_zero_aux {R : Type} [CommRing R]
    {A B C D : Scheme.{0}} [A.IsSeparated] [B.IsSeparated] [C.IsSeparated] [D.IsSeparated]
    {sA : A ⟶ Spec (CommRingCat.of R)} {sB : B ⟶ Spec (CommRingCat.of R)}
    {sC : C ⟶ Spec (CommRingCat.of R)} {sD : D ⟶ Spec (CommRingCat.of R)}
    {iso' : A ⟶ B} {inv' : B ⟶ A} (hinv' : inv' ≫ iso' = 𝟙 B)
    (hiso'' : iso' ≫ sB = sA) (hinv_s'' : inv' ≫ sA = sB)
    {ωA : A ⟶ A} {ωB : B ⟶ B} (hsq_ω' : ωA ≫ iso' = iso' ≫ ωB)
    (hωA : ωA ≫ sA = sA) (hωB : ωB ≫ sB = sB)
    {σA : A ⟶ A} {σB : B ⟶ B} (hsq_σ' : σA ≫ iso' = iso' ≫ σB)
    (hσA : σA ≫ sA = sA) (hσB : σB ≫ sB = sB)
    {jC : C ⟶ A} {jD : D ⟶ B} {k' : C ⟶ D} (hsq_j' : jC ≫ iso' = k' ≫ jD)
    (hjC : jC ≫ sA = sC) (hjD : jD ≫ sB = sD) (hk'' : k' ≫ sD = sC)
    (hA : Nonempty (FinAffineCover A)) (hB : Nonempty (FinAffineCover B))
    (hC : Nonempty (FinAffineCover C)) (hD : Nonempty (FinAffineCover D))
    (n : ℤ) (ζ : R) (w0' : H_dR sB hB n)
    (hw0_ne' : w0' ≠ zeroHC)
    (hw0_ω' : applyPullbackC hωB hB hB n w0' = smulHC ζ w0')
    (hw0_σ' : applyPullbackC hσB hB hB n w0' = negHC w0')
    (hw0_D' : applyPullbackC hjD hD hB n w0' = zeroHC) :
    let w1' := H_dR_pullback hiso'' hA hB n w0'
    w1' ≠ 0 ∧
    H_dR_pullback hωA hA hA n w1' = ζ • w1' ∧
    applyPullbackC hσA hA hA n w1' = negHC w1' ∧
    applyPullbackC hjC hC hA n w1' = zeroHC := by
  rw [zeroHC_eq] at hw0_ne'
  rw [applyPullbackC_eq, smulHC_eq] at hw0_ω'
  rw [applyPullbackC_eq, negHC_eq] at hw0_σ'
  rw [applyPullbackC_eq, zeroHC_eq] at hw0_D'
  refine ⟨pullback_iso_ne_zero hinv' hinv_s'' hiso'' hB hA n hw0_ne', ?_, ?_, ?_⟩
  · rw [pullback_square_bridge hsq_ω' hωA hiso'' hiso'' hωB hA hA hB hB n w0', hw0_ω', map_smul]
  · rw [applyPullbackC_eq, negHC_eq, pullback_square_bridge hsq_σ' hσA hiso'' hiso'' hσB hA hA hB hB n w0',
      hw0_σ', map_neg]
  · rw [applyPullbackC_eq, zeroHC_eq, pullback_square_bridge hsq_j' hjC hiso'' hk'' hjD hC hA hD hB n w0',
      hw0_D', map_zero]

private lemma mem_H_dR_cyclic_zeta_of_eq {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hH : H.IsHomogeneous 6)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0) (n : ℤ)
    (v : H_dR (FptCyclicHomotopy.sT L H hH) (FptCyclicHomotopy.tkHasFinAffineCover L H hH) n)
    (hv : H_dR_pullback (FptCyclicHomotopy.omegaTK_comp_sT L H hH ζ hζ)
      (FptCyclicHomotopy.tkHasFinAffineCover L H hH)
      (FptCyclicHomotopy.tkHasFinAffineCover L H hH) n v = ζ • v) :
    v ∈ FptCyclicHomotopy.H_dR_cyclic_zeta hH ζ hζ n := by
  rw [FptCyclicHomotopy.H_dR_cyclic_zeta, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, hv, sub_self]

private lemma eqToHom_refl_comp {X Y : Scheme.{0}} (f : X ⟶ Y) (g : X ⟶ Y)
    (h : f = g ≫ eqToHom (rfl : Y = Y)) : f = g := by
  rw [eqToHom_refl, Category.comp_id] at h
  exact h

private lemma transport_biEigen_res_zero_field_eq {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hH : H.IsHomogeneous 6)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {Y U V : Scheme.{0}} [Y.IsSeparated] [U.IsSeparated] [V.IsSeparated]
    {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sU : U ⟶ Spec (CommRingCat.of L)} {sV : V ⟶ Spec (CommRingCat.of L)}
    {iso : FptCyclicHomotopy.CyclicThreefold L H hH ⟶ Y}
    {inv : Y ⟶ FptCyclicHomotopy.CyclicThreefold L H hH} (hinv : inv ≫ iso = 𝟙 Y)
    (hiso' : iso ≫ sY = FptCyclicHomotopy.sT L H hH)
    (hinv_s' : inv ≫ FptCyclicHomotopy.sT L H hH = sY)
    {ωY : Y ⟶ Y}
    (hsq_ω : FptCyclicHomotopy.omegaTK L H hH ζ hζ ≫ iso = iso ≫ ωY)
    (hωY : ωY ≫ sY = sY)
    {σX : FptCyclicHomotopy.CyclicThreefold L H hH ⟶ FptCyclicHomotopy.CyclicThreefold L H hH}
    {σY : Y ⟶ Y} (hsq_σ : σX ≫ iso = iso ≫ σY)
    (hσX : σX ≫ FptCyclicHomotopy.sT L H hH = FptCyclicHomotopy.sT L H hH)
    (hσY : σY ≫ sY = sY)
    {jU : U ⟶ FptCyclicHomotopy.CyclicThreefold L H hH} {jV : V ⟶ Y} {k : U ⟶ V}
    (hsq_j : jU ≫ iso = k ≫ jV)
    (hjU : jU ≫ FptCyclicHomotopy.sT L H hH = sU) (hjV : jV ≫ sY = sV)
    (hk' : k ≫ sV = sU)
    (hY : Nonempty (FinAffineCover Y))
    (hU : Nonempty (FinAffineCover U)) (hV : Nonempty (FinAffineCover V))
    (n : ℤ) (w0 : H_dR sY hY n)
    (hw0_ne : w0 ≠ zeroHC)
    (hw0_ω : applyPullbackC hωY hY hY n w0 = smulHC ζ w0)
    (hw0_σ : applyPullbackC hσY hY hY n w0 = negHC w0)
    (hw0_V : applyPullbackC hjV hV hY n w0 = zeroHC) :
    ∃ w : FptCyclicHomotopy.H_dR_cyclic_zeta hH ζ hζ n,
      w ≠ 0 ∧
      applyPullbackC (c := @Field.toCommRing L _) hσX
        (FptCyclicHomotopy.tkHasFinAffineCover L H hH)
        (FptCyclicHomotopy.tkHasFinAffineCover L H hH) n w.1 =
        negHC (c := @Field.toCommRing L _) w.1 ∧
      applyPullbackC (c := @Field.toCommRing L _) hjU hU
        (FptCyclicHomotopy.tkHasFinAffineCover L H hH) n w.1 =
        zeroHC (c := @Field.toCommRing L _) := by
  obtain ⟨hw1_ne, hw1_ω, hw1_σ, hw1_U⟩ :=
    transport_biEigen_res_zero_aux hinv hiso' hinv_s' hsq_ω
      (FptCyclicHomotopy.omegaTK_comp_sT L H hH ζ hζ) hωY
      hsq_σ hσX hσY hsq_j hjU hjV hk'
      (FptCyclicHomotopy.tkHasFinAffineCover L H hH) hY hU hV n ζ w0 hw0_ne hw0_ω hw0_σ hw0_V
  exact ⟨⟨_, mem_H_dR_cyclic_zeta_of_eq hH ζ hζ n _ hw1_ω⟩,
    fun h0 => hw1_ne (congrArg Subtype.val h0), hw1_σ, hw1_U⟩

lemma transport_biEigen_res_zero_field {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hH : H.IsHomogeneous 6)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {c2 : CommRingBox L} (hc : @Field.toCommRing L _ = c2.ring)
    {Y U V : Scheme.{0}} [Y.IsSeparated] [U.IsSeparated] [V.IsSeparated]
    {sY : Y ⟶ Spec (@CommRingCat.of L c2.ring)}
    {sU : U ⟶ Spec (CommRingCat.of L)} {sV : V ⟶ Spec (@CommRingCat.of L c2.ring)}
    {iso : FptCyclicHomotopy.CyclicThreefold L H hH ⟶ Y}
    {inv : Y ⟶ FptCyclicHomotopy.CyclicThreefold L H hH} (hinv : inv ≫ iso = 𝟙 Y)
    (hiso : iso ≫ sY =
      FptCyclicHomotopy.sT L H hH ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hinv_s : inv ≫ FptCyclicHomotopy.sT L H hH =
      sY ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc.symm))
    {ωY : Y ⟶ Y}
    (hsq_ω : FptCyclicHomotopy.omegaTK L H hH ζ hζ ≫ iso = iso ≫ ωY)
    (hωY : ωY ≫ sY = sY)
    {σX : FptCyclicHomotopy.CyclicThreefold L H hH ⟶ FptCyclicHomotopy.CyclicThreefold L H hH}
    {σY : Y ⟶ Y} (hsq_σ : σX ≫ iso = iso ≫ σY)
    (hσX : σX ≫ FptCyclicHomotopy.sT L H hH = FptCyclicHomotopy.sT L H hH)
    (hσY : σY ≫ sY = sY)
    {jU : U ⟶ FptCyclicHomotopy.CyclicThreefold L H hH} {jV : V ⟶ Y} {k : U ⟶ V}
    (hsq_j : jU ≫ iso = k ≫ jV)
    (hjU : jU ≫ FptCyclicHomotopy.sT L H hH = sU) (hjV : jV ≫ sY = sV)
    (hk : k ≫ sV = sU ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hY : Nonempty (FinAffineCover Y))
    (hU : Nonempty (FinAffineCover U)) (hV : Nonempty (FinAffineCover V))
    (n : ℤ) (w0 : @H_dR L c2.ring Y sY hY n)
    (hw0_ne : w0 ≠ zeroHC (c := c2.ring))
    (hw0_ω : applyPullbackC (c := c2.ring) hωY hY hY n w0 = smulHC (c := c2.ring) ζ w0)
    (hw0_σ : applyPullbackC (c := c2.ring) hσY hY hY n w0 = negHC (c := c2.ring) w0)
    (hw0_V : applyPullbackC (c := c2.ring) hjV hV hY n w0 = zeroHC (c := c2.ring)) :
    ∃ w : FptCyclicHomotopy.H_dR_cyclic_zeta hH ζ hζ n,
      w ≠ 0 ∧
      applyPullbackC (c := @Field.toCommRing L _) hσX
        (FptCyclicHomotopy.tkHasFinAffineCover L H hH)
        (FptCyclicHomotopy.tkHasFinAffineCover L H hH) n w.1 =
        negHC (c := @Field.toCommRing L _) w.1 ∧
      applyPullbackC (c := @Field.toCommRing L _) hjU hU
        (FptCyclicHomotopy.tkHasFinAffineCover L H hH) n w.1 =
        zeroHC (c := @Field.toCommRing L _) := by
  rcases c2 with ⟨c2⟩
  dsimp only at hc sY sV hiso hinv_s hωY hσY hjV hk w0 hw0_ne hw0_ω hw0_σ hw0_V
  subst hc
  exact transport_biEigen_res_zero_field_eq hH ζ hζ hinv
    (eqToHom_refl_comp _ _ hiso) (eqToHom_refl_comp _ _ hinv_s)
    hsq_ω hωY hsq_σ hσX hσY hsq_j hjU hjV (eqToHom_refl_comp _ _ hk)
    hY hU hV n w0 hw0_ne hw0_ω hw0_σ hw0_V

lemma hcK : (@Field.toCommRing K _) = (inferInstance : CommRing K) := rfl

lemma cyclicToTK_comp_sTK_switch :
    cyclicToTK ≫ sTK =
      sT_cyc ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of K c)) hcK) := by
  simpa using cyclicToTK_comp_sTK

/-- Transport of a top-degree trace functional from `CyclicThreefold K genericH` to `T_K`. -/
def trFunTK_of_cyclic
    (trCyc : @H_dR K (@Field.toCommRing K _) T_cyc sT_cyc
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 → K)
    (y : H_dR sTK ⟨tkCover4⟩ 6) : K :=
  trCyc (pullbackSwitch hcK cyclicToTK_comp_sTK_switch
    ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ ⟨tkCover4⟩ 6 y)

theorem trFunTK_of_cyclic_add
    (trCyc : @H_dR K (@Field.toCommRing K _) T_cyc sT_cyc
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 → K)
    (hadd : ∀ x y, trCyc (addHC (c := @Field.toCommRing K _) x y) = trCyc x + trCyc y)
    (y₁ y₂ : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunTK_of_cyclic trCyc (y₁ + y₂) =
      trFunTK_of_cyclic trCyc y₁ + trFunTK_of_cyclic trCyc y₂ := by
  unfold trFunTK_of_cyclic
  rw [show y₁ + y₂ = addHC y₁ y₂ from rfl,
    pullbackSwitch_add hcK cyclicToTK_comp_sTK_switch _ _ 6 y₁ y₂, hadd]

theorem trFunTK_of_cyclic_smul
    (trCyc : @H_dR K (@Field.toCommRing K _) T_cyc sT_cyc
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 → K)
    (hsmul : ∀ (a : K) x, trCyc (smulHC (c := @Field.toCommRing K _) a x) = a * trCyc x)
    (a : K) (y : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunTK_of_cyclic trCyc (a • y) = a * trFunTK_of_cyclic trCyc y := by
  unfold trFunTK_of_cyclic
  rw [show a • y = smulHC a y from rfl,
    pullbackSwitch_smul hcK cyclicToTK_comp_sTK_switch _ _ 6 a y, hsmul]

theorem trFunTK_of_cyclic_omega
    (trCyc : @H_dR K (@Field.toCommRing K _) T_cyc sT_cyc
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 → K)
    (hω : ∀ x, trCyc (applyPullbackC (c := @Field.toCommRing K _)
      (FptCyclicHomotopy.omegaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous
        zeta3K zeta3K_sq_add_add_one)
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 x) = trCyc x)
    (y : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunTK_of_cyclic trCyc (H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) =
      trFunTK_of_cyclic trCyc y := by
  unfold trFunTK_of_cyclic
  rw [← applyPullbackC_eq omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y]
  exact trFun_pullbackSwitch_invar (c1 := @Field.toCommRing K _) (c2 := inferInstance) hcK
    cyclicToTK_comp_omegaTK.symm cyclicToTK_comp_sTK_switch
    (FptCyclicHomotopy.omegaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous
      zeta3K zeta3K_sq_add_add_one)
    omegaTK_comp_sTK
    ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ ⟨tkCover4⟩ 6
    trCyc hω y

theorem trFunTK_of_cyclic_sigma
    (trCyc : @H_dR K (@Field.toCommRing K _) T_cyc sT_cyc
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 → K)
    (hσ : ∀ x, trCyc (applyPullbackC (c := @Field.toCommRing K _)
      (FptCyclicHomotopy.sigmaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous
        genericH_sigmaP3)
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩
      ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ 6 x) = trCyc x)
    (y : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunTK_of_cyclic trCyc (H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) =
      trFunTK_of_cyclic trCyc y := by
  unfold trFunTK_of_cyclic
  rw [← applyPullbackC_eq sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y]
  exact trFun_pullbackSwitch_invar (c1 := @Field.toCommRing K _) (c2 := inferInstance) hcK
    cyclicToTK_comp_sigmaTK.symm cyclicToTK_comp_sTK_switch
    (FptCyclicHomotopy.sigmaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous genericH_sigmaP3)
    sigmaTK_comp_sTK
    ⟨FptCyclicHomotopy.tkStdCover K FptSymbols.genericH genericH_isHomogeneous⟩ ⟨tkCover4⟩ 6
    trCyc hσ y

end CohomologyTrace

end FptDerivedBridge


