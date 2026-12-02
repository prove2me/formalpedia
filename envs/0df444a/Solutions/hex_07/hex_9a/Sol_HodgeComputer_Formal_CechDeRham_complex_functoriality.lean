-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.complex_functoriality
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:09:30.115177+00:00
-- url     : https://prove2.me/submissions/0bd9f6eb-f502-4407-a496-df06fc64b625

import Definitions.hex_66.hex_4b.Def_HodgeComputerFormal_CechDeRham_Complex
import Theorems.hex_aa.hex_2e.Thm_HodgeComputer_Formal_CechDeRham_complex_refinement

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section ComplexFunctorialityProof

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

private theorem refinementMap_mapH_eq_coverIso [X.IsSeparated] (U V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m) (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j)) (n : ℤ) :
    (refinementMap sX U V ρ hρ).mapH n = (coverIso sX U V n).toLinearMap :=
  HodgeComputer.Formal.CechDeRham.complex_refinement.{u}.refinementMap_mapH_eq_coverIso sX U V ρ hρ n

private lemma coverIso_symm [X.IsSeparated] (U V : FinAffineCover X) (n : ℤ) :
    (coverIso sX U V n).symm = coverIso sX V U n :=
  HodgeComputer.Formal.CechDeRham.complex_refinement.{u}.coverIso_symm sX U V n

/-- Right-cover refinement chain map `Tot(E(A, B)) → Tot(E(A, R))` for a refinement `ρ : R → B`. -/
private def doubleCechMapRightLin {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (A B R : FinAffineCover X) (ρ : Fin R.m → Fin B.m)
    (hρ : ∀ k : Fin R.m, R.open_ k ≤ B.open_ (ρ k)) (m : ℕ) :
    (doubleCechBicomplex sX A B).totObj m →ₗ[K] (doubleCechBicomplex sX A R).totObj m where
  toFun x r b hrb p a hpa α γ :=
    have hinterR : R.inter γ ≤ B.inter (ρ ∘ γ) :=
      le_iInf fun k => (opensInter_le R.open_ γ k).trans (hρ (γ k))
    deRhamSecRes sX (inf_le_inf_left (A.inter α) hinterR) p (x r b hrb p a hpa α (ρ ∘ γ))
  map_add' _ _ := by funext r b hrb p a hpa α γ; exact map_add _ _ _
  map_smul' k _ := by
    funext r b hrb p a hpa α γ
    exact map_smul (deRhamSecRes sX (inf_le_inf_left (A.inter α)
      (le_iInf fun j => (opensInter_le R.open_ γ j).trans (hρ (γ j)))) p) k _

private lemma doubleCechMapRight_comm_dH {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (A B R : FinAffineCover X) (ρ : Fin R.m → Fin B.m)
    (hρ : ∀ k : Fin R.m, R.open_ k ≤ B.open_ (ρ k))
    (m r0 b p a : ℕ) (hrbd : r0 + 1 + b = m + 1) (hpa : PLift (p + a = r0 + 1))
    (x : (doubleCechBicomplex sX A B).totObj m)
    (α : Fin (a + 1) → Fin A.m) (γ : Fin (b + 1) → Fin R.m) :
    (doubleCechBicomplex sX A R).dH r0 b (doubleCechMapRightLin sX A B R ρ hρ m x r0 b ⟨by omega⟩)
        p a hpa α γ =
    deRhamSecRes sX (inf_le_inf_left (A.inter α)
      (le_iInf fun k => (opensInter_le R.open_ γ k).trans (hρ (γ k)))) p
      ((doubleCechBicomplex sX A B).dH r0 b (x r0 b ⟨by omega⟩) p a hpa α (ρ ∘ γ)) := by
  have hpad : p + a = r0 + 1 := hpa.down
  have hinterR : R.inter γ ≤ B.inter (ρ ∘ γ) :=
    le_iInf fun k => (opensInter_le R.open_ γ k).trans (hρ (γ k))
  cases p with
  | zero =>
    cases a with
    | zero =>
      change (0 : deRhamSec sX (A.inter α ⊓ R.inter γ) 0) =
        deRhamSecRes sX (inf_le_inf_left (A.inter α) hinterR) 0 0
      exact (map_zero _).symm
    | succ a' =>
      change ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX
            (inf_le_inf_right (R.inter γ) (opensInter_le_face A.open_ α i)) 0
            (deRhamSecRes sX
              (inf_le_inf_left (A.inter (α ∘ i.succAbove)) hinterR) 0
              (x r0 b ⟨by omega⟩ 0 a' ⟨by omega⟩ (α ∘ i.succAbove) (ρ ∘ γ))) =
        deRhamSecRes sX (inf_le_inf_left (A.inter α) hinterR) 0
          (∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX
              (inf_le_inf_right (B.inter (ρ ∘ γ)) (opensInter_le_face A.open_ α i)) 0
              (x r0 b ⟨by omega⟩ 0 a' ⟨by omega⟩ (α ∘ i.succAbove) (ρ ∘ γ)))
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  | succ p' =>
    cases a with
    | zero => exact (deRhamMap_diff _ p' _).symm
    | succ a' =>
      change deRhamDiff K _ p'
          (deRhamSecRes sX (inf_le_inf_left (A.inter α) hinterR) p'
            (x r0 b ⟨by omega⟩ p' (a' + 1) ⟨by omega⟩ α (ρ ∘ γ))) +
          (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX
              (inf_le_inf_right (R.inter γ) (opensInter_le_face A.open_ α i)) (p' + 1)
              (deRhamSecRes sX
                (inf_le_inf_left (A.inter (α ∘ i.succAbove)) hinterR) (p' + 1)
                (x r0 b ⟨by omega⟩ (p' + 1) a' ⟨by omega⟩ (α ∘ i.succAbove) (ρ ∘ γ))) =
        deRhamSecRes sX (inf_le_inf_left (A.inter α) hinterR) (p' + 1)
          (deRhamDiff K _ p' (x r0 b ⟨by omega⟩ p' (a' + 1) ⟨by omega⟩ α (ρ ∘ γ)) +
          (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX
              (inf_le_inf_right (B.inter (ρ ∘ γ)) (opensInter_le_face A.open_ α i))
              (p' + 1)
              (x r0 b ⟨by omega⟩ (p' + 1) a' ⟨by omega⟩ (α ∘ i.succAbove) (ρ ∘ γ)))
      rw [map_add, deRhamMap_diff, map_zsmul, map_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ => by
        rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

private def doubleCechMapRight {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (A B R : FinAffineCover X) (ρ : Fin R.m → Fin B.m)
    (hρ : ∀ k : Fin R.m, R.open_ k ≤ B.open_ (ρ k)) :
    KChainMap (doubleCechBicomplex sX A B).tot (doubleCechBicomplex sX A R).tot where
  f := fun d => match d with
    | Int.ofNat m => doubleCechMapRightLin sX A B R ρ hρ m
    | Int.negSucc _ => 0
  comm := fun d => match d with
    | Int.ofNat m => LinearMap.ext fun (x : (doubleCechBicomplex sX A B).totObj m) => by
      funext r b hrb p a hpa α γ
      have hrbd : r + b = m + 1 := hrb.down
      have hinterR : ∀ {b' : ℕ} (γ' : Fin (b' + 1) → Fin R.m), R.inter γ' ≤ B.inter (ρ ∘ γ') :=
        fun γ' => le_iInf fun k => (opensInter_le R.open_ γ' k).trans (hρ (γ' k))
      change (doubleCechBicomplex sX A R).totD m (doubleCechMapRightLin sX A B R ρ hρ m x)
          r b hrb p a hpa α γ =
        deRhamSecRes sX (inf_le_inf_left (A.inter α) (hinterR γ)) p
          ((doubleCechBicomplex sX A B).totD m x r b hrb p a hpa α (ρ ∘ γ))
      cases r with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          rw [KBicomplex.totD_zero_succ, KBicomplex.totD_zero_succ]
          change ∑ j : Fin (b' + 2), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (A.inter α) (opensInter_le_face R.open_ γ j)) p
                (deRhamSecRes sX (inf_le_inf_left (A.inter α) (hinterR (γ ∘ j.succAbove))) p
                  (x 0 b' ⟨by omega⟩ p a hpa α (ρ ∘ γ ∘ j.succAbove))) =
            deRhamSecRes sX (inf_le_inf_left (A.inter α) (hinterR γ)) p
              (∑ j : Fin (b' + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX
                  (inf_le_inf_left (A.inter α) (opensInter_le_face B.open_ (ρ ∘ γ) j)) p
                  (x 0 b' ⟨by omega⟩ p a hpa α ((ρ ∘ γ) ∘ j.succAbove)))
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]; rfl
      | succ r0 =>
        have hcommDH := doubleCechMapRight_comm_dH sX A B R ρ hρ m r0 b p a hrbd hpa x α γ
        cases b with
        | zero =>
          rw [KBicomplex.totD_succ_zero, KBicomplex.totD_succ_zero]
          exact hcommDH
        | succ b' =>
          rw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_succ]
          change (doubleCechBicomplex sX A R).dH r0 (b' + 1)
                (doubleCechMapRightLin sX A B R ρ hρ m x r0 (b' + 1) ⟨by omega⟩) p a hpa α γ +
              (-1 : ℤ) ^ (r0 + 1) • ∑ j : Fin (b' + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX
                  (inf_le_inf_left (A.inter α) (opensInter_le_face R.open_ γ j)) p
                  (deRhamSecRes sX
                    (inf_le_inf_left (A.inter α) (hinterR (γ ∘ j.succAbove))) p
                    (x (r0 + 1) b' ⟨by omega⟩ p a hpa α (ρ ∘ γ ∘ j.succAbove))) =
            deRhamSecRes sX (inf_le_inf_left (A.inter α) (hinterR γ)) p
              ((doubleCechBicomplex sX A B).dH r0 (b' + 1) (x r0 (b' + 1) ⟨by omega⟩) p a hpa α
                  (ρ ∘ γ) +
              (-1 : ℤ) ^ (r0 + 1) • ∑ j : Fin (b' + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX
                  (inf_le_inf_left (A.inter α) (opensInter_le_face B.open_ (ρ ∘ γ) j)) p
                  (x (r0 + 1) b' ⟨by omega⟩ p a hpa α ((ρ ∘ γ) ∘ j.succAbove)))
          rw [map_add, hcommDH, map_zsmul, map_sum]
          congr 2
          refine Finset.sum_congr rfl fun j _ => by
            rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]; rfl
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      funext r b hrb p a hpa α γ
      change (0 : deRhamSec sX (A.inter α ⊓ R.inter γ) p) =
        deRhamSecRes sX (inf_le_inf_left (A.inter α)
          (le_iInf fun k => (opensInter_le R.open_ γ k).trans (hρ (γ k)))) p 0
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private lemma doubleCechMapRight_comp_incl {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (A B R : FinAffineCover X) (ρ : Fin R.m → Fin B.m)
    (hρ : ∀ k : Fin R.m, R.open_ k ≤ B.open_ (ρ k)) :
    (doubleCechMapRight sX A B R ρ hρ).comp (doubleCechIncl sX A B) = doubleCechIncl sX A R := by
  apply KChainMap.ext; intro d; cases d with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (c : (cechDeRhamBicomplex sX A).totObj m) => ?_
    funext r b hrb p a hpa α γ
    have hrbd : r + b = m := hrb.down
    have hinterR : R.inter γ ≤ B.inter (ρ ∘ γ) :=
      le_iInf fun k => (opensInter_le R.open_ γ k).trans (hρ (γ k))
    cases b with
    | succ b' =>
      change deRhamSecRes sX (inf_le_inf_left (A.inter α) hinterR) p 0 =
        (0 : deRhamSec sX (A.inter α ⊓ R.inter γ) p)
      exact map_zero _
    | zero =>
      have hrm : r = m := by omega
      subst hrm
      change deRhamSecRes sX (inf_le_inf_left (A.inter α) hinterR) p
          (deRhamSecRes sX (inf_le_left (a := A.inter α) (b := B.inter (ρ ∘ γ))) p
            (c p a hpa α)) =
        deRhamSecRes sX (inf_le_left (a := A.inter α) (b := R.inter γ)) p
          (c p a hpa α)
      rw [deRhamSecRes_comp_apply]

private lemma doubleCechMapLeft_comp_incl {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (A B R : FinAffineCover X) (ρ : Fin R.m → Fin B.m)
    (hρ : ∀ k : Fin R.m, R.open_ k ≤ B.open_ (ρ k)) :
    (((doubleCechSwap sX A R).comp (doubleCechMapRight sX A B R ρ hρ)).comp
        (doubleCechSwap sX B A)).comp (doubleCechIncl sX B A) =
      (doubleCechIncl sX R A).comp (refinementMap sX B R ρ hρ) := by
  apply KChainMap.ext; intro d; cases d with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (c : (cechDeRhamBicomplex sX B).totObj m) => ?_
    funext r b hrb p a hpa γ α
    have hrbd : r + b = m := hrb.down
    have hpad : p + a = r := hpa.down
    have hinterR : R.inter γ ≤ B.inter (ρ ∘ γ) :=
      le_iInf fun k => (opensInter_le R.open_ γ k).trans (hρ (γ k))
    cases b with
    | succ b' =>
      change (-1 : ℤ) ^ ((b' + 1) * a) •
          deRhamSecRes sX (le_of_eq (inf_comm (a := R.inter γ) (b := A.inter α))) p
            (deRhamSecRes sX (inf_le_inf_left (A.inter α) hinterR) p
              ((-1 : ℤ) ^ (a * (b' + 1)) •
                deRhamSecRes sX (le_of_eq (inf_comm (a := A.inter α) (b := B.inter (ρ ∘ γ)))) p
                  (0 : deRhamSec sX (B.inter (ρ ∘ γ) ⊓ A.inter α) p))) = 0
      simp only [map_zero, smul_zero]
    | zero =>
      have hrm : r = m := by omega
      subst hrm
      have hm_pa : p + a = r := hpad
      -- In `doubleCechSwap B A`, `doubleCechIncl B A` is evaluated at `(p + a, 0)` where `p + a = r`!
      subst hm_pa
      change (-1 : ℤ) ^ (0 * a) •
          deRhamSecRes sX (le_of_eq (inf_comm (a := R.inter γ) (b := A.inter α))) p
            (deRhamSecRes sX (inf_le_inf_left (A.inter α) hinterR) p
              ((-1 : ℤ) ^ (a * 0) •
                deRhamSecRes sX (le_of_eq (inf_comm (a := A.inter α) (b := B.inter (ρ ∘ γ)))) p
                  (deRhamSecRes sX (inf_le_left (a := B.inter (ρ ∘ γ)) (b := A.inter α)) p
                    (c p a ⟨rfl⟩ (ρ ∘ γ))))) =
        deRhamSecRes sX (inf_le_left (a := R.inter γ) (b := A.inter α)) p
          ((refinementMap sX B R ρ hρ).f (Int.ofNat (p + a)) c p a ⟨rfl⟩ γ)
      rw [refinementMap_apply]
      have hRcomp := deRhamSecRes_comp_apply sX
        (inf_le_left (a := R.inter γ) (b := A.inter α))
        ((le_iInf fun k => (opensInter_le R.open_ γ k).trans (hρ (γ k))) :
          R.inter γ ≤ opensInter B.open_ (ρ ∘ γ))
        p (c p a ⟨rfl⟩ (ρ ∘ γ))
      refine Eq.trans ?_ hRcomp.symm
      simp only [zero_mul, mul_zero, pow_zero, one_zsmul, deRhamSecRes_comp_apply]
      rfl

/-- **Transitive Cocycle Law for Cover Independence:**
`(coverIso U V).trans (coverIso V W) = coverIso U W`. -/
theorem coverIso_trans [X.IsSeparated] (U V W : FinAffineCover X) (n : ℤ) :
    (coverIso sX U V n).trans (coverIso sX V W n) = coverIso sX U W n := by
  let R : FinAffineCover X := (U.interCover V).interCover W
  let pU : Fin R.m → Fin U.m := fun k => U.interCoverLeft V ((U.interCover V).interCoverLeft W k)
  let pV : Fin R.m → Fin V.m := fun k => U.interCoverRight V ((U.interCover V).interCoverLeft W k)
  let pW : Fin R.m → Fin W.m := fun k => (U.interCover V).interCoverRight W k
  have hpU : ∀ k, R.open_ k ≤ U.open_ (pU k) := fun k =>
    ((U.interCover V).interCoverLeft_le W k).trans (U.interCoverLeft_le V _)
  have hpV : ∀ k, R.open_ k ≤ V.open_ (pV k) := fun k =>
    ((U.interCover V).interCoverLeft_le W k).trans (U.interCoverRight_le V _)
  have hpW : ∀ k, R.open_ k ≤ W.open_ (pW k) := fun k =>
    (U.interCover V).interCoverRight_le W k
  have hpost : ∀ (A B : FinAffineCover X) (ρ : Fin R.m → Fin B.m)
      (hρ : ∀ k, R.open_ k ≤ B.open_ (ρ k)),
      (refinementMap sX B R ρ hρ).mapH n ∘ₗ (coverIso sX A B n).toLinearMap =
        (coverIso sX A R n).toLinearMap := by
    intro A B ρ hρ
    let mapR1 := doubleCechMapRight sX A B R ρ hρ
    let mapR2 := ((doubleCechSwap sX A R).comp mapR1).comp (doubleCechSwap sX B A)
    have hsq1 := doubleCechMapRight_comp_incl sX A B R ρ hρ
    have hsq2 := doubleCechMapLeft_comp_incl sX A B R ρ hρ
    refine LinearMap.ext fun x => ?_
    apply (doubleCechIncl_isQuasiIso sX R A n).1
    have h2 := LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) hsq2)
      ((coverIso sX A B n) x)
    rw [KChainMap.mapH_comp (ψ := mapR2) (φ := doubleCechIncl sX B A),
        KChainMap.mapH_comp (ψ := doubleCechIncl sX R A) (φ := refinementMap sX B R ρ hρ)] at h2
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2 ⊢
    rw [← h2]
    have hcov : (doubleCechIncl sX B A).mapH n (coverIso sX A B n x) =
        (doubleCechSwap sX A B).mapH n ((doubleCechIncl sX A B).mapH n x) :=
      ((doubleCechIncl_isQuasiIso sX B A).equiv n).apply_symm_apply _
    rw [hcov]
    have hm2 : mapR2.mapH n ((doubleCechSwap sX A B).mapH n ((doubleCechIncl sX A B).mapH n x)) =
        (doubleCechSwap sX A R).mapH n (mapR1.mapH n ((doubleCechIncl sX A B).mapH n x)) := by
      have hc := KChainMap.mapH_comp (doubleCechSwap sX A R) mapR1 n
      have hc2 := KChainMap.mapH_comp ((doubleCechSwap sX A R).comp mapR1) (doubleCechSwap sX B A) n
      change (((doubleCechSwap sX A R).comp mapR1).comp (doubleCechSwap sX B A)).mapH n
          ((doubleCechSwap sX A B).mapH n ((doubleCechIncl sX A B).mapH n x)) = _
      rw [hc2, hc]
      simp only [LinearMap.comp_apply]
      have hid := LinearMap.congr_fun
        (KChainMap.mapH_comp (doubleCechSwap sX B A) (doubleCechSwap sX A B) n).symm
        ((doubleCechIncl sX A B).mapH n x)
      rw [doubleCechSwap_comp_self, KChainMap.mapH_id] at hid
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hid
      rw [hid]
    have h1 := LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) hsq1) x
    rw [KChainMap.mapH_comp] at h1
    simp only [LinearMap.comp_apply] at h1
    rw [hm2, h1]
    exact (((doubleCechIncl_isQuasiIso sX R A).equiv n).apply_symm_apply _).symm
  -- Now cancel the bijection `(refinementMap W R pW).mapH n`!
  ext x
  apply (coverIso sX W R n).injective
  have hW_eq := refinementMap_mapH_eq_coverIso sX W R pW hpW n
  have hV_eq := refinementMap_mapH_eq_coverIso sX V R pV hpV n
  have h1 := LinearMap.congr_fun (hpost V W pW hpW) (coverIso sX U V n x)
  have h2 := LinearMap.congr_fun (hpost U V pV hpV) x
  have h3 := LinearMap.congr_fun (hpost U W pW hpW) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply] at h1 h2 h3 ⊢
  rw [hW_eq] at h1 h3
  rw [hV_eq] at h2
  exact h1.trans (h2.trans h3.symm)

lemma H_dR_equiv_comp_coverIso {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X))
    (U V : FinAffineCover X) (n : ℤ) :
    (coverIso sX U V n).trans (H_dR_equiv sX hX V n) = H_dR_equiv sX hX U n :=
  coverIso_trans sX U V (Classical.choice hX) n

/-- Any two pairs of compatible covers `(U₁, V₁, ρ₁)` and `(U₂, V₂, ρ₂)` for a `K`-morphism
`f : X ⟶ Y` induce the exact same pullback map `H_dR sY hY n →ₗ[K] H_dR sX hX n`! -/
theorem pullbackChainMap_wellDefined {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (U₁ U₂ : FinAffineCover X) (V₁ V₂ : FinAffineCover Y)
    (ρ₁ : Fin U₁.m → Fin V₁.m) (hρ₁ : ∀ i, U₁.open_ i ≤ f ⁻¹ᵁ V₁.open_ (ρ₁ i))
    (ρ₂ : Fin U₂.m → Fin V₂.m) (hρ₂ : ∀ i, U₂.open_ i ≤ f ⁻¹ᵁ V₂.open_ (ρ₂ i)) (n : ℤ) :
    (H_dR_equiv sX hX U₁ n).toLinearMap ∘ₗ (pullbackChainMap hf U₁ V₁ ρ₁ hρ₁).mapH n ∘ₗ
        (H_dR_equiv sY hY V₁ n).symm.toLinearMap =
      (H_dR_equiv sX hX U₂ n).toLinearMap ∘ₗ (pullbackChainMap hf U₂ V₂ ρ₂ hρ₂).mapH n ∘ₗ
        (H_dR_equiv sY hY V₂ n).symm.toLinearMap := by
  -- Pass to common refinements `U := U₁ ∩ U₂` and `V := V₁ ∩ V₂`!
  let U : FinAffineCover X := U₁.interCover U₂
  let V : FinAffineCover Y := V₁.interCover V₂
  let ρ : Fin U.m → Fin V.m := fun k =>
    finProdFinEquiv (ρ₁ (U₁.interCoverLeft U₂ k), ρ₂ (U₁.interCoverRight U₂ k))
  have hρ : ∀ k, U.open_ k ≤ f ⁻¹ᵁ V.open_ (ρ k) := by
    intro k x hx
    change f x ∈ V₁.open_ (finProdFinEquiv.symm (ρ k)).1 ⊓ V₂.open_ (finProdFinEquiv.symm (ρ k)).2
    have hsymm : finProdFinEquiv.symm (ρ k) =
        (ρ₁ (U₁.interCoverLeft U₂ k), ρ₂ (U₁.interCoverRight U₂ k)) :=
      Equiv.symm_apply_apply _ _
    rw [hsymm]
    exact ⟨hρ₁ _ (U₁.interCoverLeft_le U₂ k hx), hρ₂ _ (U₁.interCoverRight_le U₂ k hx)⟩
  have hside : ∀ (U₀ : FinAffineCover X) (V₀ : FinAffineCover Y)
      (ρ₀ : Fin U₀.m → Fin V₀.m) (hρ₀ : ∀ i, U₀.open_ i ≤ f ⁻¹ᵁ V₀.open_ (ρ₀ i))
      (πU : Fin U.m → Fin U₀.m) (hπU : ∀ k, U.open_ k ≤ U₀.open_ (πU k))
      (πV : Fin V.m → Fin V₀.m) (hπV : ∀ l, V.open_ l ≤ V₀.open_ (πV l))
      (hcomm : ∀ k, ρ₀ (πU k) = πV (ρ k)),
      (H_dR_equiv sX hX U₀ n).toLinearMap ∘ₗ (pullbackChainMap hf U₀ V₀ ρ₀ hρ₀).mapH n ∘ₗ
          (H_dR_equiv sY hY V₀ n).symm.toLinearMap =
        (H_dR_equiv sX hX U n).toLinearMap ∘ₗ (pullbackChainMap hf U V ρ hρ).mapH n ∘ₗ
          (H_dR_equiv sY hY V n).symm.toLinearMap := by
    intro U₀ V₀ ρ₀ hρ₀ πU hπU πV hπV hcomm
    have hchain : (refinementMap sX U₀ U πU hπU).comp (pullbackChainMap hf U₀ V₀ ρ₀ hρ₀) =
        (pullbackChainMap hf U V ρ hρ).comp (refinementMap sY V₀ V πV hπV) := by
      have hL := pullbackChainMap_comp (f := 𝟙 X) (g := f) (Category.id_comp sX) hf
        U U₀ V₀ πU hπU ρ₀ hρ₀
      have hR := pullbackChainMap_comp (f := f) (g := 𝟙 Y) hf (Category.id_comp sY)
        U V V₀ ρ hρ πV hπV
      have hfun : ρ₀ ∘ πU = πV ∘ ρ := funext hcomm
      apply KChainMap.ext; intro d; cases d with
      | negSucc _ => exact LinearMap.ext fun _ => rfl
      | ofNat m =>
        refine LinearMap.ext fun (c : (cechDeRhamBicomplex sY V₀).totObj m) => ?_
        have h1 := LinearMap.congr_fun (congrArg (fun φ => φ.f (Int.ofNat m)) hL) c
        have h2 := LinearMap.congr_fun (congrArg (fun φ => φ.f (Int.ofNat m)) hR) c
        funext p q h α
        have h1' := congrFun (congrFun (congrFun (congrFun h1 p) q) h) α
        have h2' := congrFun (congrFun (congrFun (congrFun h2 p) q) h) α
        change ((pullbackChainMap (f := 𝟙 X) (Category.id_comp sX) U U₀ πU hπU).comp
              (pullbackChainMap hf U₀ V₀ ρ₀ hρ₀)).f (Int.ofNat m) c p q h α =
          ((pullbackChainMap hf U V ρ hρ).comp
              (pullbackChainMap (f := 𝟙 Y) (Category.id_comp sY) V V₀ πV hπV)).f
            (Int.ofNat m) c p q h α
        have hsec : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin V₀.m) (_ : γ₁ = γ₂)
            (h₁ : U.inter α ≤ (𝟙 X ≫ f) ⁻¹ᵁ V₀.inter γ₁)
            (h₂ : U.inter α ≤ (f ≫ 𝟙 Y) ⁻¹ᵁ V₀.inter γ₂),
            deRhamMap (secPullback (sX := sX) (f := 𝟙 X ≫ f) (by rw [Category.id_comp]; exact hf) h₁) p
              (c p q h γ₁) =
            deRhamMap (secPullback (sX := sX) (f := f ≫ 𝟙 Y) (by rw [Category.assoc, Category.id_comp]; exact hf) h₂) p
              (c p q h γ₂) := by
          intro γ₁ γ₂ hγ h₁ h₂
          subst hγ
          refine congrArg (fun φ => deRhamMap φ p (c p q h γ₁)) ?_
          ext a
          change ((𝟙 X ≫ f).appLE _ _ h₁).hom a = ((f ≫ 𝟙 Y).appLE _ _ h₂).hom a
          simp [Scheme.Hom.appLE]
          rfl
        exact h1'.trans ((hsec ((ρ₀ ∘ πU) ∘ α) ((πV ∘ ρ) ∘ α) (by rw [hfun]) _ _).trans h2'.symm)
    refine LinearMap.ext fun y => ?_
    have hH := LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) hchain)
      ((H_dR_equiv sY hY V₀ n).symm y)
    rw [KChainMap.mapH_comp, KChainMap.mapH_comp,
        refinementMap_mapH_eq_coverIso, refinementMap_mapH_eq_coverIso] at hH
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hH ⊢
    have hL_eq : H_dR_equiv sX hX U n (coverIso sX U₀ U n
        ((pullbackChainMap hf U₀ V₀ ρ₀ hρ₀).mapH n ((H_dR_equiv sY hY V₀ n).symm y))) =
        H_dR_equiv sX hX U₀ n
          ((pullbackChainMap hf U₀ V₀ ρ₀ hρ₀).mapH n ((H_dR_equiv sY hY V₀ n).symm y)) := by
      have := LinearEquiv.congr_fun (H_dR_equiv_comp_coverIso sX hX U₀ U n)
        ((pullbackChainMap hf U₀ V₀ ρ₀ hρ₀).mapH n ((H_dR_equiv sY hY V₀ n).symm y))
      simpa [LinearEquiv.trans_apply] using this
    have hR_eq : coverIso sY V₀ V n ((H_dR_equiv sY hY V₀ n).symm y) =
        (H_dR_equiv sY hY V n).symm y := by
      apply (H_dR_equiv sY hY V n).injective
      rw [LinearEquiv.apply_symm_apply]
      have := LinearEquiv.congr_fun (H_dR_equiv_comp_coverIso sY hY V₀ V n)
        ((H_dR_equiv sY hY V₀ n).symm y)
      simpa [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using this
    rw [← hL_eq, hH, hR_eq]
  have h1 := hside U₁ V₁ ρ₁ hρ₁ (U₁.interCoverLeft U₂) (U₁.interCoverLeft_le U₂)
    (V₁.interCoverLeft V₂) (V₁.interCoverLeft_le V₂)
    (fun k => by simp [ρ, FinAffineCover.interCoverLeft])
  have h2 := hside U₂ V₂ ρ₂ hρ₂ (U₁.interCoverRight U₂) (U₁.interCoverRight_le U₂)
    (V₁.interCoverRight V₂) (V₁.interCoverRight_le V₂)
    (fun k => by simp [ρ, FinAffineCover.interCoverRight])
  exact h1.trans h2.symm

/-- `H_dR_pullback` agrees with `pullbackChainMap` for ANY compatible pair of covers `(U, V, ρ)`! -/
lemma H_dR_pullback_eq_pullbackChainMap {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (U : FinAffineCover X) (V : FinAffineCover Y)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i)) (n : ℤ) :
    H_dR_pullback hf hX hY n =
      (H_dR_equiv sX hX U n).toLinearMap ∘ₗ (pullbackChainMap hf U V ρ hρ).mapH n ∘ₗ
        (H_dR_equiv sY hY V n).symm.toLinearMap :=
  pullbackChainMap_wellDefined hf hX hY _ U _ V _ _ ρ hρ n

lemma H_dR_pullback_id {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X)) (n : ℤ) :
    H_dR_pullback (f := 𝟙 X) (Category.id_comp sX) hX hX n = LinearMap.id := by
  let U := Classical.choice hX
  rw [H_dR_pullback_eq_pullbackChainMap (f := 𝟙 X) (Category.id_comp sX) hX hX U U id
      (fun _ => le_refl _) n]
  change (H_dR_equiv sX hX U n).toLinearMap ∘ₗ (refinementMap sX U U id (fun _ => le_refl _)).mapH n ∘ₗ
      (H_dR_equiv sX hX U n).symm.toLinearMap = LinearMap.id
  rw [refinementMap_id, KChainMap.mapH_id]
  ext x
  exact (H_dR_equiv sX hX U n).apply_symm_apply x

lemma H_dR_pullback_comp {X Y Z : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) :
    H_dR_pullback (f := f ≫ g) (by rw [Category.assoc, hg, hf]) hX hZ n =
      (H_dR_pullback hf hX hY n).comp (H_dR_pullback hg hY hZ n) := by
  let W := Classical.choice hZ
  obtain ⟨V, ρ₂, hρ₂⟩ := FinAffineCover.exists_refining_preimage hY g W
  obtain ⟨U, ρ₁, hρ₁⟩ := FinAffineCover.exists_refining_preimage hX f V
  rw [H_dR_pullback_eq_pullbackChainMap hf hX hY U V ρ₁ hρ₁ n,
      H_dR_pullback_eq_pullbackChainMap hg hY hZ V W ρ₂ hρ₂ n,
      H_dR_pullback_eq_pullbackChainMap (f := f ≫ g) (by rw [Category.assoc, hg, hf]) hX hZ U W
        (ρ₂ ∘ ρ₁) (fun i => (hρ₁ i).trans (fun _ hx => hρ₂ (ρ₁ i) hx)) n,
      ← pullbackChainMap_comp hf hg U V W ρ₁ hρ₁ ρ₂ hρ₂,
      KChainMap.mapH_comp]
  ext z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

end ComplexFunctorialityProof

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.ComplexFunctorialityBundle.{u} where
  coverIso_trans := @HodgeComputer.CechDeRham.coverIso_trans.{u}
  H_dR_equiv_comp_coverIso := @HodgeComputer.CechDeRham.H_dR_equiv_comp_coverIso.{u}
  pullbackChainMap_wellDefined := @HodgeComputer.CechDeRham.pullbackChainMap_wellDefined.{u}
  H_dR_pullback_eq_pullbackChainMap := @HodgeComputer.CechDeRham.H_dR_pullback_eq_pullbackChainMap.{u}
  H_dR_pullback_id := @HodgeComputer.CechDeRham.H_dR_pullback_id.{u}
  H_dR_pullback_comp := @HodgeComputer.CechDeRham.H_dR_pullback_comp.{u}
