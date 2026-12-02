-- Prove2me | Definitions.hex_68.hex_44.Def_HodgeComputerFormal_CechDeRham_PurityLocal_Chain
-- name    : HodgeComputerFormal_CechDeRham_PurityLocal_Chain
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:26:23.714235+00:00
-- url     : https://prove2.me/theorems/684447de-cbe5-5936-877c-72662f19f75b
-- title:
--   HodgeComputer definitions: CechDeRham PurityLocal Chain
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_PurityLocal_Chain` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PurityLocal.lean

import Definitions.hex_b5.hex_59.Def_HodgeComputerFormal_CechDeRham_PurityLocal_Prep

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u v

private lemma neg_one_pow_zsmul_add {M : Type*} [AddCommGroup M] (k : ℕ) (x y : M) :
    (-1 : ℤ) ^ k • (x + y) = (-1 : ℤ) ^ k • x + (-1 : ℤ) ^ k • y :=
  zsmul_add x y ((-1 : ℤ) ^ k)

private lemma neg_one_pow_zsmul_smul {K : Type*} [Field K] {M : Type*}
    [AddCommGroup M] [Module K M] (k : ℕ) (r : K) (x : M) :
    (-1 : ℤ) ^ k • (r • x) = r • ((-1 : ℤ) ^ k • x) := by
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [h, one_zsmul, one_zsmul]
  · rw [h, neg_one_zsmul, neg_one_zsmul, smul_neg]

section AffinePurityChain

variable {K : Type u} [Field K] [CharZero K]
variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
variable (hTop : IsAffineOpen (⊤ : X.Opens))
variable {c : ℕ} (t : Fin c → Sec sX ⊤)

/-- Linear equivalence on the 1-open cover `singleOpenCover hTop`:
`cechAltSubmodule sX (singleOpenCover hTop).open_ p 0 ≃ₗ[K] algCechDeRhamObj K t p 0`. -/
private abbrev cechSingleToOrdLin (p : ℕ) :
    cechAltSubmodule sX (singleOpenCover hTop).open_ p 0 →ₗ[K] algCechDeRhamObj K t p 0 where
  toFun := fun x α =>
    deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p
      (deRhamMap (secEqEquiv sX (singleOpenCover_inter_eq hTop)).toAlgHom p
        (x.1 (fun _ : Fin 1 => (0 : Fin 1))))
  map_add' := fun x₁ x₂ => by
    funext α
    have h1 := map_add (deRhamMap (secEqEquiv sX (singleOpenCover_inter_eq hTop)).toAlgHom p)
      (x₁.1 (fun _ : Fin 1 => (0 : Fin 1))) (x₂.1 (fun _ : Fin 1 => (0 : Fin 1)))
    exact (congrArg (deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p) h1).trans
      (map_add (deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p) _ _)
  map_smul' := fun r x => by
    funext α
    have h1 := map_smul (deRhamMap (secEqEquiv sX (singleOpenCover_inter_eq hTop)).toAlgHom p)
      r (x.1 (fun _ : Fin 1 => (0 : Fin 1)))
    exact (congrArg (deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p) h1).trans
      (map_smul (deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p) r _)

omit [CharZero K] in
private lemma cechSingleToOrd_inj (p : ℕ) :
    Function.Injective (cechSingleToOrdLin sX hTop t p) := by
  let eTop := secEqEquiv sX (singleOpenCover_inter_eq hTop)
  intro x₁ x₂ hEq
  apply Subtype.ext; funext γ
  have hγ : γ = fun _ : Fin 1 => (0 : Fin 1) := by funext i; exact Subsingleton.elim _ _
  subst hγ
  have h0 := congrFun hEq (ordEmpty c)
  have h1 := congrArg (fun ω => deRhamMap eTop.symm.toAlgHom p
    (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).symm.toAlgHom p ω)) h0
  dsimp only [cechSingleToOrdLin, LinearMap.coe_mk, AddHom.coe_mk] at h1
  have hl : deRhamMap eTop.symm.toAlgHom p
      (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).symm.toAlgHom p
        (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).toAlgHom p
          (deRhamMap eTop.toAlgHom p (x₁.1 (fun _ : Fin 1 => (0 : Fin 1)))))) =
      x₁.1 (fun _ : Fin 1 => (0 : Fin 1)) :=
    (congrArg (deRhamMap eTop.symm.toAlgHom p)
      (deRhamMap_algEquiv_symm_apply (locEmptyEquivK (K := K) t (ordEmpty c)) p _)).trans
      (deRhamMap_algEquiv_symm_apply eTop p _)
  have hr : deRhamMap eTop.symm.toAlgHom p
      (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).symm.toAlgHom p
        (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).toAlgHom p
          (deRhamMap eTop.toAlgHom p (x₂.1 (fun _ : Fin 1 => (0 : Fin 1)))))) =
      x₂.1 (fun _ : Fin 1 => (0 : Fin 1)) :=
    (congrArg (deRhamMap eTop.symm.toAlgHom p)
      (deRhamMap_algEquiv_symm_apply (locEmptyEquivK (K := K) t (ordEmpty c)) p _)).trans
      (deRhamMap_algEquiv_symm_apply eTop p _)
  exact hl.symm.trans (h1.trans hr)

private lemma cechSingleToOrd_surj (p : ℕ) :
    Function.Surjective (cechSingleToOrdLin sX hTop t p) := by
  let eTop := secEqEquiv sX (singleOpenCover_inter_eq hTop)
  intro g
  refine ⟨⟨fun γ =>
    have hγ : γ = fun _ : Fin 1 => (0 : Fin 1) := by funext i; exact Subsingleton.elim _ _
    deRhamSecRes sX (le_of_eq (by rw [hγ])) p
      (deRhamMap eTop.symm.toAlgHom p
        (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).symm.toAlgHom p (g (ordEmpty c)))),
    isAltCech_zero sX (singleOpenCover hTop).open_ p _⟩, ?_⟩
  funext α
  have hα := ordEmpty_unique α
  subst hα
  dsimp only [cechSingleToOrdLin, LinearMap.coe_mk, AddHom.coe_mk]
  have hres := LinearMap.congr_fun (deRhamSecRes_id sX _ p)
    (deRhamMap eTop.symm.toAlgHom p
      (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).symm.toAlgHom p (g (ordEmpty c))))
  have h1 := congrArg (deRhamMap eTop.toAlgHom p) hres
  have h2 := h1.trans (deRhamMap_algEquiv_apply_symm eTop p _)
  exact (congrArg (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).toAlgHom p) h2).trans
    (deRhamMap_algEquiv_apply_symm (locEmptyEquivK (K := K) t (ordEmpty c)) p (g (ordEmpty c)))

def cechSingleToOrd (p : ℕ) :
    cechAltSubmodule sX (singleOpenCover hTop).open_ p 0 ≃ₗ[K] algCechDeRhamObj K t p 0 :=
  LinearEquiv.ofBijective (cechSingleToOrdLin sX hTop t p)
    ⟨cechSingleToOrd_inj sX hTop t p, cechSingleToOrd_surj sX hTop t p⟩

lemma cechAltToOrd_dH (p q : ℕ)
    (x : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t).open_ p q) :
    cechAltToOrd sX hTop t (p + 1) q
        ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dH p q x) =
      algCechDeRhamDH (K := K) t p (q + 1) (cechAltToOrd sX hTop t p q x) := by
  funext α
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom (p + 1)
      (deRhamDiff K _ p (x.1 α)) =
    deRhamDiff K _ p (deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p (x.1 α))
  exact deRhamMap_diff _ p (x.1 α)

lemma cechAltToOrd_dV (p q : ℕ)
    (x : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t).open_ p q) :
    cechAltToOrd sX hTop t p (q + 1)
        ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dV p q x) =
      algCechDeRhamDV (K := K) t p (q + 1) (cechAltToOrd sX hTop t p q x) :=
  funext fun α => cechAltToOrd_dV_raw sX hTop t p q x α

lemma cechSingleToOrd_dH (p : ℕ)
    (x : cechAltSubmodule sX (singleOpenCover hTop).open_ p 0) :
    cechSingleToOrd sX hTop t (p + 1) ((cechAltBicomplex sX (singleOpenCover hTop)).dH p 0 x) =
      algCechDeRhamDH (K := K) t p 0 (cechSingleToOrd sX hTop t p x) := by
  funext α
  change deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom (p + 1)
      (deRhamMap _ (p + 1) (deRhamDiff K _ p (x.1 (fun _ => 0)))) =
    deRhamDiff K _ p (deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p
      (deRhamMap _ p (x.1 (fun _ => 0))))
  rw [deRhamMap_diff, deRhamMap_diff]

/-- Pullback chain map restricted to alternating complexes `cechAltComplex sX CovX → cechAltComplex (U.ι ≫ sX) CovU`. -/
def pullbackAltSingle :
    KChainMap
      (cechAltComplex sX (singleOpenCover hTop))
      (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)) := by
  let ρ : Fin (basicOpenCover sX hTop t).m → Fin (singleOpenCover hTop).m := fun _ => 0
  have hρ : ∀ i, (basicOpenCover sX hTop t).open_ i ≤
      (basicOpenSup sX t).ι ⁻¹ᵁ (singleOpenCover hTop).open_ (ρ i) := fun _ _ _ => trivial
  let φ := pullbackChainMap (f := (basicOpenSup sX t).ι) (sY := sX) rfl
    (basicOpenCover sX hTop t) (singleOpenCover hTop) ρ hρ
  let inclX := cechAltIncl sX (singleOpenCover hTop)
  let inclU := cechAltIncl ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)
  let fNat : ∀ m : ℕ,
      (cechAltComplex sX (singleOpenCover hTop)).obj (Int.ofNat m) →ₗ[K]
      (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).obj (Int.ofNat m) := fun m =>
    { toFun := fun x p q h =>
        ⟨(φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) x)) p q h, by
          cases q with
          | zero => exact isAltCech_zero ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p _
          | succ q' =>
            have hx0 : x p (q' + 1) h = 0 :=
              @Subsingleton.elim _ (cechAltSubmodule_subsingleton_of_ge sX
                (singleOpenCover hTop).open_ p (q' + 1) (Nat.succ_le_succ (Nat.zero_le q'))) _ 0
            have hval : (φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) x)) p (q' + 1) h = 0 := by
              funext α
              change deRhamMap (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl _) p
                  ((x p (q' + 1) h).1 (ρ ∘ α)) = 0
              rw [hx0]; exact map_zero _
            rw [hval]
            exact (cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX)
              (basicOpenSubFam sX t) p (q' + 1)).zero_mem⟩
      map_add' := fun x₁ x₂ => by
        funext p q h; apply Subtype.ext
        have htot : φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) (x₁ + x₂)) =
            φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) x₁) +
            φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) x₂) := by
          rw [map_add, map_add]
        exact congrFun (congrFun (congrFun htot p) q) h
      map_smul' := fun r x => by
        funext p q h; apply Subtype.ext
        have htot : φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) (r • x)) =
            r • φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) x) := by
          rw [map_smul, map_smul]
        exact congrFun (congrFun (congrFun htot p) q) h }
  refine
    { f := fun n => match n with
        | Int.ofNat m => fNat m
        | Int.negSucc _ => 0
      comm := fun n => match n with
        | Int.ofNat m => LinearMap.ext fun x => by
            have h1 := inclU.comm_apply (Int.ofNat m) (fNat m x)
            have h2 := φ.comm_apply (Int.ofNat m) (inclX.f (Int.ofNat m) x)
            have h3 := inclX.comm_apply (Int.ofNat m) x
            have hval0 : inclU.f (Int.ofNat m) (fNat m x) = φ.f (Int.ofNat m) (inclX.f (Int.ofNat m) x) := rfl
            have hval1 : inclU.f (Int.ofNat m + 1) (fNat (m + 1)
                ((cechAltComplex sX (singleOpenCover hTop)).d (Int.ofNat m) x)) =
                φ.f (Int.ofNat m + 1) (inclX.f (Int.ofNat m + 1)
                  ((cechAltComplex sX (singleOpenCover hTop)).d (Int.ofNat m) x)) := rfl
            have hEq : inclU.f (Int.ofNat m + 1) ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
                  (basicOpenCover sX hTop t)).d (Int.ofNat m) (fNat m x)) =
                inclU.f (Int.ofNat m + 1) (fNat (m + 1)
                  ((cechAltComplex sX (singleOpenCover hTop)).d (Int.ofNat m) x)) := by
              rw [← h1, hval0, h2, h3, ← hval1]
            funext p q h; apply Subtype.ext
            exact congrFun (congrFun (congrFun hEq p) q) h
        | Int.negSucc 0 => LinearMap.ext fun _ => by
            funext p q h; apply Subtype.ext; funext α
            exact (congrFun (congrFun (congrFun (congrFun (map_zero (φ.f (Int.ofNat 0))) p) q) h) α).symm
        | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl }

lemma pullbackAltSingle_sq :
    let ρ : Fin (basicOpenCover sX hTop t).m → Fin (singleOpenCover hTop).m := fun _ => 0
    have hρ : ∀ i, (basicOpenCover sX hTop t).open_ i ≤
        (basicOpenSup sX t).ι ⁻¹ᵁ (singleOpenCover hTop).open_ (ρ i) := fun _ _ _ => trivial
    (pullbackChainMap (f := (basicOpenSup sX t).ι) (sY := sX) rfl
        (basicOpenCover sX hTop t) (singleOpenCover hTop) ρ hρ).comp
      (cechAltIncl sX (singleOpenCover hTop)) =
    (cechAltIncl ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).comp
      (pullbackAltSingle sX hTop t) := by
  apply KChainMap.ext; intro n; cases n with
  | ofNat _ => exact LinearMap.ext fun _ => rfl
  | negSucc _ => exact LinearMap.ext fun _ => rfl

/-- Compatibility of `pullbackAltSingle` in Čech degree `0` with `algCechDeRhamDV p 0`. -/
lemma cechAltToOrd_pullback_zero (p : ℕ)
    (x : (cechAltBicomplex sX (singleOpenCover hTop)).totObj p) :
    cechAltToOrd sX hTop t p 0 (((pullbackAltSingle sX hTop t).f (Int.ofNat p) x) p 0 ⟨add_zero p⟩) =
      algCechDeRhamDV (K := K) t p 0 (cechSingleToOrd sX hTop t p (x p 0 ⟨add_zero p⟩)) := by
  funext α
  let ω0 : deRhamSec sX (opensInter (singleOpenCover hTop).open_ (fun _ : Fin 1 => (0 : Fin 1))) p :=
    (x p 0 ⟨add_zero p⟩).1 (fun _ : Fin 1 => (0 : Fin 1))
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
      (deRhamMap (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl _) p ω0) =
    ∑ k : Fin 1, (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p
        (cechSingleToOrd sX hTop t p (x p 0 ⟨add_zero p⟩) (ordFace k α))
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_zsmul]
  let eTop : Sec sX (opensInter (singleOpenCover hTop).open_ (fun _ : Fin 1 => (0 : Fin 1))) ≃ₐ[K]
      Sec sX ⊤ :=
    secEqEquiv sX (singleOpenCover_inter_eq hTop)
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
      (deRhamMap (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl _) p ω0) =
    deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset 0 α)) p
      (deRhamMap (locEmptyEquivK (K := K) t (ordFace 0 α)).toAlgHom p
        (deRhamMap eTop.toAlgHom p ω0))
  rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
  refine congrArg (fun φ => deRhamMap φ p ω0) ?_
  ext a
  apply (locSubToCovU sX hTop t α).injective
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  have h0 := AlgHom.congr_fun (locSubToCovU_zero sX hTop t α) (eTop a)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h0
  rw [h0]
  have haux : ∀ (O : X.Opens) (hO : O = ⊤) (a' : Sec sX O)
      (hle : opensInter (basicOpenSubFam sX t) α ≤ (basicOpenSup sX t).ι ⁻¹ᵁ O),
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl hle a' =
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) (U := (⊤ : X.Opens)) rfl
        (fun _ _ => trivial) (secEqEquiv sX hO a') := by
    intro O hO a' hle; subst hO; rfl
  exact haux _ (singleOpenCover_inter_eq hTop) a _

lemma objEq_sub_nat (n' : ℕ) : Int.ofNat (n' + 1) - 1 = Int.ofNat n' := by
  change (n' + 1 : ℤ) - 1 = (n' : ℤ); omega

/-- Extract the second component of `Fib(pullbackAltSingle)` in degree `n' + 1` as a `totObj n'`. -/
def fibAltSnd (n' : ℕ) :
    (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (n' + 1)) →ₗ[K]
      (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totObj n' :=
  ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).objEq
    (objEq_sub_nat n')).toLinearMap.comp (LinearMap.snd K _ _)

lemma fibAltSnd_d (m : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat m)) :
    fibAltSnd sX hTop t m ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat m) xy) =
      (pullbackAltSingle sX hTop t).f (Int.ofNat m) xy.1 -
        (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dEq
          (sub_add_cancel (Int.ofNat m) 1) xy.2 := by
  have hcomp : ∀ (C : KComplex.{u, u} K) (i j : ℤ) (h1 : i = j) (h2 : j = i) (z : C.obj i),
      C.objEq h2 (C.objEq h1 z) = z := by intro C i j h1 h2 z; subst h1; rfl
  exact hcomp (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
    (Int.ofNat m) (Int.ofNat m + 1 - 1) _ _ _

lemma fibAltSnd_dEq_nat (m' : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dEq
        (sub_add_cancel (Int.ofNat (m' + 1)) 1) xy.2 =
      (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
        (fibAltSnd sX hTop t m' xy) := by
  have haux : ∀ (C : KComplex.{u, u} K) (i j : ℤ) (hij : i = j) (hik : i + 1 = Int.ofNat (m' + 1))
      (hjk : j + 1 = Int.ofNat (m' + 1)) (z : C.obj i),
      C.dEq hik z = C.dEq hjk (C.objEq hij z) := by
    intro C i j hij hik hjk z; subst hij; rfl
  exact haux (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
    (Int.ofNat (m' + 1) - 1) (Int.ofNat m') (objEq_sub_nat m')
    (sub_add_cancel (Int.ofNat (m' + 1)) 1) rfl xy.2

/-- Degree-`n` linear map `Fib(pullbackAltSingle)^n → Tot(algCechDeRham)^n`. -/
def fibAltToAlgFun (n : ℕ) :
    (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat n) →ₗ[K]
      (algCechDeRhamBicomplex K (Sec sX ⊤) t).totObj n where
  toFun xy p q h :=
    match q, h with
    | 0, h =>
      have hp : p = n := by have := h.down; omega
      hp ▸ cechSingleToOrd sX hTop t n (xy.1 n 0 ⟨add_zero n⟩)
    | q' + 1, h =>
      match n, h with
      | 0, h => absurd h.down (by omega)
      | n' + 1, h =>
        (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q'
          (fibAltSnd sX hTop t n' xy p q' ⟨by have := h.down; omega⟩)
  map_add' xy₁ xy₂ := by
    funext p q h
    cases q with
    | zero =>
      have hp : p = n := by have := h.down; omega
      subst hp
      exact map_add (cechSingleToOrd sX hTop t p) _ _
    | succ q' =>
      cases n with
      | zero => exact absurd h.down (by omega)
      | succ n' =>
        let a₁ : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q' :=
          fibAltSnd sX hTop t n' xy₁ p q' ⟨by have := h.down; omega⟩
        let a₂ : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q' :=
          fibAltSnd sX hTop t n' xy₂ p q' ⟨by have := h.down; omega⟩
        have hsum : (fibAltSnd sX hTop t n' (xy₁ + xy₂) p q' ⟨by have := h.down; omega⟩ :
            cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q') = a₁ + a₂ := by
          rw [map_add]; rfl
        have h1 : cechAltToOrd sX hTop t p q'
            (fibAltSnd sX hTop t n' (xy₁ + xy₂) p q' ⟨by have := h.down; omega⟩) =
            cechAltToOrd sX hTop t p q' a₁ + cechAltToOrd sX hTop t p q' a₂ :=
          (congrArg (cechAltToOrd sX hTop t p q') hsum).trans (map_add _ a₁ a₂)
        exact (congrArg ((-1 : ℤ) ^ (p + q') • ·) h1).trans
          (neg_one_pow_zsmul_add (p + q') _ _)
  map_smul' r xy := by
    funext p q h
    cases q with
    | zero =>
      have hp : p = n := by have := h.down; omega
      subst hp
      exact map_smul (cechSingleToOrd sX hTop t p) r _
    | succ q' =>
      cases n with
      | zero => exact absurd h.down (by omega)
      | succ n' =>
        let a : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q' :=
          fibAltSnd sX hTop t n' xy p q' ⟨by have := h.down; omega⟩
        have hsm : (fibAltSnd sX hTop t n' (r • xy) p q' ⟨by have := h.down; omega⟩ :
            cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q') = r • a := by
          rw [map_smul]; rfl
        have h1 : cechAltToOrd sX hTop t p q'
            (fibAltSnd sX hTop t n' (r • xy) p q' ⟨by have := h.down; omega⟩) =
            r • cechAltToOrd sX hTop t p q' a :=
          (congrArg (cechAltToOrd sX hTop t p q') hsm).trans (map_smul _ r a)
        exact (congrArg ((-1 : ℤ) ^ (p + q') • ·) h1).trans
          (neg_one_pow_zsmul_smul (K := K) (p + q') r _)

lemma fibAltSnd_d_succ (m' : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1)))
    (p q : ℕ) (h : PLift (p + q = m' + 1)) :
    fibAltSnd sX hTop t (m' + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) p q h =
      ((pullbackAltSingle sX hTop t).f (Int.ofNat (m' + 1)) xy.1) p q h -
        (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
          (fibAltSnd sX hTop t m' xy) p q h := by
  have h1 := fibAltSnd_d sX hTop t (m' + 1) xy
  rw [fibAltSnd_dEq_nat sX hTop t m' xy] at h1
  exact congrFun (congrFun (congrFun h1 p) q) h

end AffinePurityChain

end HodgeComputer.CechDeRham


