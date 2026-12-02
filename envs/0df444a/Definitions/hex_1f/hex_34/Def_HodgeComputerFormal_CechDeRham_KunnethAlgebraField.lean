-- Prove2me | Definitions.hex_1f.hex_34.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebraField
-- name    : HodgeComputerFormal_CechDeRham_KunnethAlgebraField
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:15:11.596842+00:00
-- url     : https://prove2.me/theorems/1f34def6-7a15-5f6d-b868-9f1405b14cb4
-- title:
--   KunnethAlgebraField: Cohomology Complex and Algebraic Künneth Map over a Field
-- statement:
--   Defines `cohomComplex`, `tensorCohomPair`, `kunnethAlgMap`, and the bundled field-Künneth
--   statement `KunnethAlgebraFieldBundle`.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethAlgebra.lean

import Definitions.hex_5c.hex_08.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebra1

/-!
# KunnethAlgebraField: Cohomology Complex and Algebraic Künneth Map over a Field

Defines `cohomComplex`, `tensorCohomPair`, `kunnethAlgMap`, and the bundled field-Künneth
statement `KunnethAlgebraFieldBundle`.
-/

set_option autoImplicit false

noncomputable section

open TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

section FieldKunneth

variable {K : Type u} [Field K]

/-- Zero-differential cohomology complex `H•(C)`. -/
abbrev cohomComplex (C : KComplex.{u, v} K) : KComplex.{u, v} K where
  obj n := C.H n
  d _ := 0
  d_comp_d _ := by ext; rfl

lemma cohomComplex_isNatSupported (C : KComplex.{u, v} K) (hC : C.IsNatSupported) :
    (cohomComplex C).IsNatSupported := fun k => by
  have hsub : Subsingleton (C.obj (Int.negSucc k)) := hC k
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with | H a =>
  induction b using Submodule.Quotient.induction_on with | H b =>
  congr 1; apply Subtype.ext; exact @Subsingleton.elim _ hsub _ _

def tensorCohomPair (A B : KComplex.{u, v} K) (hA : A.IsNatSupported) (hB : B.IsNatSupported)
    (p q : ℕ) :
    A.H (Int.ofNat p) ⊗[K] B.H (Int.ofNat q) →ₗ[K] (tensorComplex A B).H (Int.ofNat (p + q)) := by
  have hcyc : ∀ (a : A.cycles (Int.ofNat p)) (b : B.cycles (Int.ofNat q)),
      (tensorComplex A B).d (Int.ofNat (p + q)) (tensorSingle p q (a.1 ⊗ₜ[K] b.1)) = 0 := by
    intro a b
    change (tensorBicomplex A B).totD (p + q) (tensorSingle p q (a.1 ⊗ₜ[K] b.1)) = 0
    rw [tensorSingle_totD]
    have hda : A.dNat p a.1 = 0 := a.2
    have hdb : B.dNat q b.1 = 0 := b.2
    funext p' q' h
    change (if hp : p' = p + 1 then if hq : q' = q then hp ▸ hq ▸ (A.dNat p a.1 ⊗ₜ[K] b.1) else 0 else 0 :
        A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) +
      (-1 : ℤ) ^ p • (if hp : p' = p then if hq : q' = q + 1 then hp ▸ hq ▸ (a.1 ⊗ₜ[K] B.dNat q b.1) else 0 else 0 :
        A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) = 0
    rw [hda, hdb, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    have h1 : (if hp : p' = p + 1 then if hq : q' = q then hp ▸ hq ▸ (0 : A.obj (Int.ofNat (p + 1)) ⊗[K] B.obj (Int.ofNat q)) else 0 else 0 :
        A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) = 0 := by
      by_cases hp : p' = p + 1
      · subst hp; by_cases hq : q' = q
        · subst hq; simp
        · simp [hq]
      · simp [hp]
    have h2 : (if hp : p' = p then if hq : q' = q + 1 then hp ▸ hq ▸ (0 : A.obj (Int.ofNat p) ⊗[K] B.obj (Int.ofNat (q + 1))) else 0 else 0 :
        A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) = 0 := by
      by_cases hp : p' = p
      · subst hp; by_cases hq : q' = q + 1
        · subst hq; simp
        · simp [hq]
      · simp [hp]
    rw [h1, h2, smul_zero, add_zero]
  let mkB : ∀ (a : A.cycles (Int.ofNat p)), B.H (Int.ofNat q) →ₗ[K] (tensorComplex A B).H (Int.ofNat (p + q)) :=
    fun a =>
      Submodule.liftQ (B.boundariesInCycles (Int.ofNat q))
        { toFun := fun b => (tensorComplex A B).mkH (Int.ofNat (p + q))
            (tensorSingle p q (a.1 ⊗ₜ[K] b.1)) (hcyc a b)
          map_add' := fun b₁ b₂ => by
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
            rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
            change tensorSingle p q (a.1 ⊗ₜ (b₁.1 + b₂.1)) =
              tensorSingle p q (a.1 ⊗ₜ b₁.1) + tensorSingle p q (a.1 ⊗ₜ b₂.1)
            rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun r b₁ => by
            change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
            rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
            change tensorSingle p q (a.1 ⊗ₜ (r • b₁.1)) = r • tensorSingle p q (a.1 ⊗ₜ b₁.1)
            rw [TensorProduct.tmul_smul, map_smul] }
        (by
          rintro b hb
          let v : (tensorComplex A B).obj (Int.ofNat (p + q)) := tensorSingle p q (a.1 ⊗ₜ[K] b.1)
          change (tensorComplex A B).mkH (Int.ofNat (p + q)) v (hcyc a b) = 0
          rw [KComplex.mkH_eq_zero_iff]
          cases q with
          | zero =>
            obtain ⟨y, hy⟩ : b.1 ∈ B.boundaries (Int.ofNat 0) := hb
            have hsub : Subsingleton (B.obj (Int.ofNat 0 - 1)) := by
              have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
              rw [this]; exact hB 0
            have hy0 : y = 0 := @Subsingleton.elim _ hsub _ _
            have hb0 : b.1 = 0 := by rw [← hy, hy0, map_zero]
            have hts : v = 0 := by
              change tensorSingle p 0 (a.1 ⊗ₜ[K] b.1) = 0
              rw [hb0, TensorProduct.tmul_zero, map_zero]
            rw [hts]; exact Submodule.zero_mem _
          | succ q' =>
            obtain ⟨y, hy⟩ := (B.mem_boundaries_succ_iff (Int.ofNat q') b.1).mp hb
            have hy' : B.dNat q' y = b.1 := hy
            refine (KComplex.mem_boundaries_succ_iff (tensorComplex A B) (Int.ofNat (p + q')) v).mpr ?_
            refine ⟨(-1 : ℤ) ^ p • tensorSingle p q' (a.1 ⊗ₜ[K] y), ?_⟩
            change (tensorBicomplex A B).totD (p + q') ((-1 : ℤ) ^ p • tensorSingle p q' (a.1 ⊗ₜ[K] y)) =
              tensorSingle p (q' + 1) (a.1 ⊗ₜ[K] b.1)
            rw [map_zsmul, tensorSingle_totD, smul_add]
            have hda : A.dNat p a.1 = 0 := a.2
            funext p' q'' h
            change (-1 : ℤ) ^ p • (if hp : p' = p + 1 then if hq : q'' = q' then
                  hp ▸ hq ▸ (A.dNat p a.1 ⊗ₜ[K] y) else 0 else 0 :
                  A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q'')) +
                (-1 : ℤ) ^ p • ((-1 : ℤ) ^ p • (if hp : p' = p then if hq : q'' = q' + 1 then
                  hp ▸ hq ▸ (a.1 ⊗ₜ[K] B.dNat q' y) else 0 else 0 :
                  A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q''))) =
              if hp : p' = p then if hq : q'' = q' + 1 then hp ▸ hq ▸ (a.1 ⊗ₜ[K] b.1) else 0 else 0
            rw [hda, TensorProduct.zero_tmul, hy', smul_smul, ← pow_add, ← two_mul, pow_mul,
                neg_one_sq, one_pow, one_zsmul]
            have h1 : (if hp : p' = p + 1 then if hq : q'' = q' then
                hp ▸ hq ▸ (0 : A.obj (Int.ofNat (p + 1)) ⊗[K] B.obj (Int.ofNat q')) else 0 else 0 :
                A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q'')) = 0 := by
              by_cases hp : p' = p + 1
              · subst hp; by_cases hq : q'' = q'
                · subst hq; simp
                · simp [hq]
              · simp [hp]
            rw [h1, smul_zero, zero_add])
  let bilin : A.H (Int.ofNat p) →ₗ[K] B.H (Int.ofNat q) →ₗ[K] (tensorComplex A B).H (Int.ofNat (p + q)) :=
    Submodule.liftQ (A.boundariesInCycles (Int.ofNat p))
      { toFun := mkB
        map_add' := fun a₁ a₂ => LinearMap.ext fun b => by
          induction b using Submodule.Quotient.induction_on with | H b =>
          change (tensorComplex A B).mkH (Int.ofNat (p + q)) (tensorSingle p q ((a₁.1 + a₂.1) ⊗ₜ[K] b.1)) _ =
            (tensorComplex A B).mkH (Int.ofNat (p + q)) (tensorSingle p q (a₁.1 ⊗ₜ[K] b.1)) _ +
            (tensorComplex A B).mkH (Int.ofNat (p + q)) (tensorSingle p q (a₂.1 ⊗ₜ[K] b.1)) _
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
          change tensorSingle p q ((a₁.1 + a₂.1) ⊗ₜ b.1) =
            tensorSingle p q (a₁.1 ⊗ₜ b.1) + tensorSingle p q (a₂.1 ⊗ₜ b.1)
          rw [TensorProduct.add_tmul, map_add]
        map_smul' := fun r a => LinearMap.ext fun b => by
          induction b using Submodule.Quotient.induction_on with | H b =>
          change (tensorComplex A B).mkH (Int.ofNat (p + q)) (tensorSingle p q ((r • a.1) ⊗ₜ[K] b.1)) _ =
            r • (tensorComplex A B).mkH (Int.ofNat (p + q)) (tensorSingle p q (a.1 ⊗ₜ[K] b.1)) _
          change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
          change tensorSingle p q ((r • a.1) ⊗ₜ b.1) = r • tensorSingle p q (a.1 ⊗ₜ b.1)
          rw [← TensorProduct.smul_tmul', map_smul] }
      (by
        rintro a ha
        refine LinearMap.ext fun b => ?_
        induction b using Submodule.Quotient.induction_on with | H b =>
        let v : (tensorComplex A B).obj (Int.ofNat (p + q)) := tensorSingle p q (a.1 ⊗ₜ[K] b.1)
        change (tensorComplex A B).mkH (Int.ofNat (p + q)) v (hcyc a b) = 0
        rw [KComplex.mkH_eq_zero_iff]
        cases p with
        | zero =>
          obtain ⟨x, hx⟩ : a.1 ∈ A.boundaries (Int.ofNat 0) := ha
          have hsub : Subsingleton (A.obj (Int.ofNat 0 - 1)) := by
            have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
            rw [this]; exact hA 0
          have hx0 : x = 0 := @Subsingleton.elim _ hsub _ _
          have ha0 : a.1 = 0 := by rw [← hx, hx0, map_zero]
          have hts : v = 0 := by
            change tensorSingle 0 q (a.1 ⊗ₜ[K] b.1) = 0
            rw [ha0, TensorProduct.zero_tmul, map_zero]
          rw [hts]; exact Submodule.zero_mem _
        | succ p' =>
          obtain ⟨x, hx⟩ := (A.mem_boundaries_succ_iff (Int.ofNat p') a.1).mp ha
          have hx' : A.dNat p' x = a.1 := hx
          have hstep : Int.ofNat ((p' + 1) + q) = Int.ofNat ((p' + q) + 1) := by
            congr 1; omega
          have hmem : (tensorComplex A B).objEq hstep v ∈
              (tensorComplex A B).boundaries (Int.ofNat ((p' + q) + 1)) := by
            refine (KComplex.mem_boundaries_succ_iff (tensorComplex A B) (Int.ofNat (p' + q)) _).mpr ?_
            refine ⟨tensorSingle p' q (x ⊗ₜ[K] b.1), ?_⟩
            change (tensorBicomplex A B).totD (p' + q) (tensorSingle p' q (x ⊗ₜ[K] b.1)) =
              (tensorComplex A B).objEq hstep (tensorSingle (p' + 1) q (a.1 ⊗ₜ[K] b.1))
            rw [tensorSingle_totD]
            have hdb : B.dNat q b.1 = 0 := b.2
            have htr : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (v : (tensorBicomplex A B).totObj k₁)
                (p'' q'' : ℕ) (h : PLift (p'' + q'' = k₂)),
                ((tensorComplex A B).objEq (congrArg Int.ofNat hk) v) p'' q'' h =
                  v p'' q'' ⟨h.down.trans hk.symm⟩ := by
              intro k₁ k₂ hk v p'' q'' h; subst hk; rfl
            funext p'' q'' h
            rw [htr ((p' + 1) + q) ((p' + q) + 1) (by omega) _ p'' q'' h]
            change (if hp : p'' = p' + 1 then if hq : q'' = q then hp ▸ hq ▸ (A.dNat p' x ⊗ₜ[K] b.1) else 0 else 0 :
                A.obj (Int.ofNat p'') ⊗[K] B.obj (Int.ofNat q'')) +
              (-1 : ℤ) ^ p' • (if hp : p'' = p' then if hq : q'' = q + 1 then hp ▸ hq ▸ (x ⊗ₜ[K] B.dNat q b.1) else 0 else 0 :
                A.obj (Int.ofNat p'') ⊗[K] B.obj (Int.ofNat q'')) =
              if hp : p'' = p' + 1 then if hq : q'' = q then hp ▸ hq ▸ (a.1 ⊗ₜ[K] b.1) else 0 else 0
            rw [hx', hdb, TensorProduct.tmul_zero]
            have h2 : (if hp : p'' = p' then if hq : q'' = q + 1 then
                hp ▸ hq ▸ (0 : A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat (q + 1))) else 0 else 0 :
                A.obj (Int.ofNat p'') ⊗[K] B.obj (Int.ofNat q'')) = 0 := by
              by_cases hp : p'' = p'
              · subst hp; by_cases hq : q'' = q + 1
                · subst hq; simp
                · simp [hq]
              · simp [hp]
            rw [h2, smul_zero, add_zero]
          have hback : ∀ (i j : ℤ) (hij : i = j) (w : (tensorComplex A B).obj i),
              (tensorComplex A B).objEq hij w ∈ (tensorComplex A B).boundaries j →
              w ∈ (tensorComplex A B).boundaries i := by
            intro i j hij w hw; subst hij; exact hw
          exact hback _ _ hstep v hmem)
  exact TensorProduct.lift bilin

lemma tensorCohomPair_mkH (A B : KComplex.{u, v} K) (hA : A.IsNatSupported) (hB : B.IsNatSupported)
    (p q : ℕ) (a : A.obj (Int.ofNat p)) (ha : A.d (Int.ofNat p) a = 0)
    (b : B.obj (Int.ofNat q)) (hb : B.d (Int.ofNat q) b = 0) :
    tensorCohomPair A B hA hB p q (A.mkH (Int.ofNat p) a ha ⊗ₜ[K] B.mkH (Int.ofNat q) b hb) =
      (tensorComplex A B).mkH (Int.ofNat (p + q)) (tensorSingle p q (a ⊗ₜ[K] b)) (by
        change (tensorBicomplex A B).totD (p + q) (tensorSingle p q (a ⊗ₜ[K] b)) = 0
        rw [tensorSingle_totD]
        have hda : A.dNat p a = 0 := ha
        have hdb : B.dNat q b = 0 := hb
        funext p' q' h
        change (if hp : p' = p + 1 then if hq : q' = q then hp ▸ hq ▸ (A.dNat p a ⊗ₜ[K] b) else 0 else 0 :
            A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) +
          (-1 : ℤ) ^ p • (if hp : p' = p then if hq : q' = q + 1 then hp ▸ hq ▸ (a ⊗ₜ[K] B.dNat q b) else 0 else 0 :
            A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) = 0
        rw [hda, hdb, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
        have h1 : (if hp : p' = p + 1 then if hq : q' = q then hp ▸ hq ▸ (0 : A.obj (Int.ofNat (p + 1)) ⊗[K] B.obj (Int.ofNat q)) else 0 else 0 :
            A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) = 0 := by
          by_cases hp : p' = p + 1
          · subst hp; by_cases hq : q' = q
            · subst hq; simp
            · simp [hq]
          · simp [hp]
        have h2 : (if hp : p' = p then if hq : q' = q + 1 then hp ▸ hq ▸ (0 : A.obj (Int.ofNat p) ⊗[K] B.obj (Int.ofNat (q + 1))) else 0 else 0 :
            A.obj (Int.ofNat p') ⊗[K] B.obj (Int.ofNat q')) = 0 := by
          by_cases hp : p' = p
          · subst hp; by_cases hq : q' = q + 1
            · subst hq; simp
            · simp [hq]
          · simp [hp]
        rw [h1, h2, smul_zero, add_zero]) :=
  rfl

/-- Canonical total algebraic Künneth map
`kunnethAlgMap : (∀ p q, PLift (p + q = n) → H^p(A) ⊗_K H^q(B)) →ₗ[K] H^n(A ⊗_K B)`. -/
def kunnethAlgMap (A B : KComplex.{u, v} K) (hA : A.IsNatSupported) (hB : B.IsNatSupported)
    (n : ℕ) :
    (tensorBicomplex (cohomComplex A) (cohomComplex B)).totObj n →ₗ[K]
      (tensorComplex A B).H (Int.ofNat n) where
  toFun z := ∑ p : Fin (n + 1),
    (tensorComplex A B).H_equiv (show Int.ofNat (p.1 + (n - p.1)) = Int.ofNat n by
      congr 1; omega)
      (tensorCohomPair A B hA hB p.1 (n - p.1) (z p.1 (n - p.1) ⟨by omega⟩))
  map_add' z₁ z₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    let v₁ : A.H (Int.ofNat p.1) ⊗[K] B.H (Int.ofNat (n - p.1)) := z₁ p.1 (n - p.1) ⟨by omega⟩
    let v₂ : A.H (Int.ofNat p.1) ⊗[K] B.H (Int.ofNat (n - p.1)) := z₂ p.1 (n - p.1) ⟨by omega⟩
    change (tensorComplex A B).H_equiv _ (tensorCohomPair A B hA hB p.1 (n - p.1) (v₁ + v₂)) =
      (tensorComplex A B).H_equiv _ (tensorCohomPair A B hA hB p.1 (n - p.1) v₁) +
      (tensorComplex A B).H_equiv _ (tensorCohomPair A B hA hB p.1 (n - p.1) v₂)
    rw [map_add (tensorCohomPair A B hA hB p.1 (n - p.1)), map_add]
  map_smul' r z := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    let v : A.H (Int.ofNat p.1) ⊗[K] B.H (Int.ofNat (n - p.1)) := z p.1 (n - p.1) ⟨by omega⟩
    change (tensorComplex A B).H_equiv _ (tensorCohomPair A B hA hB p.1 (n - p.1) (r • v)) =
      r • (tensorComplex A B).H_equiv _ (tensorCohomPair A B hA hB p.1 (n - p.1) v)
    rw [map_smul (tensorCohomPair A B hA hB p.1 (n - p.1)), map_smul]

end FieldKunneth

/-- Bundled field-Künneth theorems: bijectivity and naturality of `kunnethAlgMap` and
`tensorChainMap_isQuasiIso`. -/
structure KunnethAlgebraFieldBundle : Prop where
  kunnethAlgMap_bijective : ∀ {K : Type u} [Field K] (A B : KComplex.{u, v} K)
    (hA : A.IsNatSupported) (hB : B.IsNatSupported) (n : ℕ),
    Function.Bijective (kunnethAlgMap A B hA hB n)
  kunnethAlgMap_natural : ∀ {K : Type u} [Field K] {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (hA₁ : A₁.IsNatSupported) (hB₁ : B₁.IsNatSupported)
    (hA₂ : A₂.IsNatSupported) (hB₂ : B₂.IsNatSupported)
    (φ : KChainMap A₁ A₂) (ψ : KChainMap B₁ B₂) (n : ℕ)
    (z : (tensorBicomplex (cohomComplex A₁) (cohomComplex B₁)).totObj n),
    (tensorChainMap φ ψ).mapH (Int.ofNat n) (kunnethAlgMap A₁ B₁ hA₁ hB₁ n z) =
      kunnethAlgMap A₂ B₂ hA₂ hB₂ n
        (fun p q h => TensorProduct.map (φ.mapH (Int.ofNat p)) (ψ.mapH (Int.ofNat q)) (z p q h))
  tensorChainMap_isQuasiIso : ∀ {K : Type u} [Field K] {A₁ A₂ B₁ B₂ : KComplex.{u, v} K},
    A₁.IsNatSupported → B₁.IsNatSupported →
    A₂.IsNatSupported → B₂.IsNatSupported →
    ∀ {φ : KChainMap A₁ A₂} {ψ : KChainMap B₁ B₂},
    φ.IsQuasiIso → ψ.IsQuasiIso →
    (tensorChainMap φ ψ).IsQuasiIso

end HodgeComputer.CechDeRham


