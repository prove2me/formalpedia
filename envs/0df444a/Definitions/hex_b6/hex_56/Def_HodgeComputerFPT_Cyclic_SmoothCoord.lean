-- Prove2me | Definitions.hex_b6.hex_56.Def_HodgeComputerFPT_Cyclic_SmoothCoord
-- name    : HodgeComputerFPT_Cyclic_SmoothCoord
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:01:19.297716+00:00
-- url     : https://prove2.me/theorems/b656b303-1362-50aa-a16f-8e1fc2e0e951
-- title:
--   # Part 4: Smooth Coordinate Basis & Affine Pole-Order Contracting Homotopy -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_Cyclic_SmoothCoord` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_28.hex_d7.Def_HodgeComputerFPT_Cyclic_AlgebraAPI
import Definitions.hex_08.hex_6a.Def_HodgeComputerFormal_CechDeRham_Bicomplex

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u v

section KBicomplexDefs

variable {K : Type u} [Field K]

/-- A morphism of first-quadrant bicomplexes `B₁ → B₂`. -/
structure KBicomplexMap (B₁ B₂ : KBicomplex.{u, v} K) where
  f : ∀ p q : ℕ, B₁.obj p q →ₗ[K] B₂.obj p q
  commH : ∀ p q : ℕ, (B₂.dH p q).comp (f p q) = (f (p + 1) q).comp (B₁.dH p q)
  commV : ∀ p q : ℕ, (B₂.dV p q).comp (f p q) = (f p (q + 1)).comp (B₁.dV p q)

namespace KBicomplexMap

lemma commH_apply {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) (p q : ℕ)
    (x : B₁.obj p q) : B₂.dH p q (Φ.f p q x) = Φ.f (p + 1) q (B₁.dH p q x) :=
  LinearMap.congr_fun (Φ.commH p q) x

lemma commV_apply {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) (p q : ℕ)
    (x : B₁.obj p q) : B₂.dV p q (Φ.f p q x) = Φ.f p (q + 1) (B₁.dV p q x) :=
  LinearMap.congr_fun (Φ.commV p q) x

/-- The `q`-th horizontal row complex `B^{•, q}` of a first-quadrant bicomplex. -/
def rowComplex (B : KBicomplex.{u, v} K) (q : ℕ) : KComplex.{u, v} K :=
  KComplex.ofNat (fun p => B.obj p q) (fun p => B.dH p q) (fun p => B.dH_dH p q)

/-- The `q`-th horizontal row chain map `B₁^{•, q} → B₂^{•, q}`. -/
def rowMap {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) (q : ℕ) :
    KChainMap (rowComplex B₁ q) (rowComplex B₂ q) where
  f n := match n with
    | Int.ofNat p => Φ.f p q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => Φ.commH p q
    | Int.negSucc 0 => LinearMap.ext fun _ => by
        change (0 : B₂.obj 0 q) = Φ.f 0 q 0; exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

/-- Degree-`m` total linear map `B₁.totObj m →ₗ[K] B₂.totObj m`. -/
def totMapFun {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) (m : ℕ) :
    B₁.totObj m →ₗ[K] B₂.totObj m where
  toFun x p q h := Φ.f p q (x p q h)
  map_add' _ _ := by funext p q h; exact map_add _ _ _
  map_smul' _ _ := by funext p q h; exact map_smul _ _ _

/-- Induced chain map on total complexes `Tot(B₁) → Tot(B₂)`. -/
def totMap {B₁ B₂ : KBicomplex.{u, v} K} (Φ : KBicomplexMap B₁ B₂) :
    KChainMap B₁.tot B₂.tot where
  f n := match n with
    | Int.ofNat m => Φ.totMapFun m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => LinearMap.ext fun (x : B₁.totObj m) => by
      funext p q h
      have hd : p + q = m + 1 := h.down
      change B₂.totD m (Φ.totMapFun m x) p q h = Φ.f p q (B₁.totD m x p q h)
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          rw [KBicomplex.totD_zero_succ, KBicomplex.totD_zero_succ]
          exact Φ.commV_apply 0 q' (x 0 q' ⟨by omega⟩)
      | succ p' =>
        cases q with
        | zero =>
          rw [KBicomplex.totD_succ_zero, KBicomplex.totD_succ_zero]
          exact Φ.commH_apply p' 0 (x p' 0 ⟨by omega⟩)
        | succ q' =>
          rw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_succ, map_add, map_zsmul]
          congr 1
          · exact Φ.commH_apply p' (q' + 1) (x p' (q' + 1) ⟨by omega⟩)
          · congr 1
            exact Φ.commV_apply (p' + 1) q' (x (p' + 1) q' ⟨by omega⟩)
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      funext p q h; change (0 : B₂.obj p q) = Φ.f p q 0; exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

end KBicomplexMap

end KBicomplexDefs

/-- Bundled bicomplex row-quasi-isomorphism theorem. -/
structure BicomplexRowQIProp : Prop where
  totMap_isQuasiIso_of_row_isQuasiIso :
    ∀ {K : Type u} [Field K] {B₁ B₂ : KBicomplex.{u, v} K}
      (Φ : KBicomplexMap B₁ B₂) (_hrow : ∀ q : ℕ, (Φ.rowMap q).IsQuasiIso),
      Φ.totMap.IsQuasiIso

/-! ## Part 4: Smooth Coordinate Basis & Affine Pole-Order Contracting Homotopy -/

section AffineHomotopy

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type u} [CommRing A] [Algebra K A]

/-- Smooth local coordinate hypothesis on an affine chart `A`: `{dh, ds_0, …, ds_{r-1}}` is a free
`A`-basis of `Ω¹_{A/K}`. -/
structure SmoothCoordData (K : Type u) [Field K] [CharZero K]
    (A : Type u) [CommRing A] [Algebra K A] (h : A) (r : ℕ) where
  s : Fin r → A
  basis : Module.Basis (Option (Fin r)) A (KaehlerDifferential K A)
  basis_none : basis none = KaehlerDifferential.D K A h
  basis_some : ∀ i, basis (some i) = KaehlerDifferential.D K A (s i)

namespace SmoothCoordData

variable {h : A} {r : ℕ} (D : SmoothCoordData K A h r)

/-- Coordinate partial derivation `∂_h : A → A` (`∂_h h = 1`, `∂_h s_i = 0`). -/
def partialH : Derivation K A A :=
  (D.basis.coord none).compDer (KaehlerDifferential.D K A)

/-- Coordinate partial derivations `∂_{s_i} : A → A` (`∂_{s_i} h = 0`, `∂_{s_i} s_j = δ_{ij}`). -/
def partialS (i : Fin r) : Derivation K A A :=
  (D.basis.coord (some i)).compDer (KaehlerDifferential.D K A)

@[simp] lemma partialH_h : D.partialH h = 1 := by
  change D.basis.coord none (KaehlerDifferential.D K A h) = 1
  rw [← D.basis_none, D.basis.coord_apply, D.basis.repr_self, Finsupp.single_eq_same]

@[simp] lemma partialH_s (i : Fin r) : D.partialH (D.s i) = 0 := by
  change D.basis.coord none (KaehlerDifferential.D K A (D.s i)) = 0
  rw [← D.basis_some i, D.basis.coord_apply, D.basis.repr_self, Finsupp.single_eq_of_ne (by simp)]

@[simp] lemma partialS_h (i : Fin r) : D.partialS i h = 0 := by
  change D.basis.coord (some i) (KaehlerDifferential.D K A h) = 0
  rw [← D.basis_none, D.basis.coord_apply, D.basis.repr_self, Finsupp.single_eq_of_ne (by simp)]

@[simp] lemma partialS_s (i j : Fin r) : D.partialS i (D.s j) = if i = j then 1 else 0 := by
  change D.basis.coord (some i) (KaehlerDifferential.D K A (D.s j)) = _
  rw [← D.basis_some j, D.basis.coord_apply, D.basis.repr_self, Finsupp.single_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

lemma D_eq_sum (a : A) :
    KaehlerDifferential.D K A a =
      D.partialH a • KaehlerDifferential.D K A h +
        ∑ i : Fin r, D.partialS i a • KaehlerDifferential.D K A (D.s i) := by
  have hrep := (D.basis.sum_repr (KaehlerDifferential.D K A a)).symm
  rw [Fintype.sum_option] at hrep
  simpa [D.basis_none, D.basis_some, partialH, partialS] using hrep

/-- On `B = CubicExt h`, the lifted `K`-derivation `B → B^{Option (Fin r)}` sending
`u ↦ e_none`, `s_i ↦ e_{some i}`, and `a ∈ A ↦ (-3 u² ∂_h(a), ∂_{s_i}(a))`.
Written directly in `CubicExt h` components (`p0, p1, p2`) so all axioms reduce by `ring` in `A`. -/
def cubicDeriv : Derivation K (CubicExt h) (Option (Fin r) → CubicExt h) where
  toFun x idx :=
    match idx with
    | none =>
      { p0 := x.p1 + 3 * h * D.partialH x.p1
        p1 := 2 * x.p2 + 3 * h * D.partialH x.p2
        p2 := -(3 * D.partialH x.p0) }
    | some i =>
      { p0 := D.partialS i x.p0
        p1 := D.partialS i x.p1
        p2 := D.partialS i x.p2 }
  map_add' x y := by
    funext idx
    cases idx with
    | none => apply CubicExt.ext <;> simp [map_add] <;> ring
    | some i => apply CubicExt.ext <;> simp [map_add]
  map_smul' k x := by
    funext idx
    cases idx with
    | none =>
      apply CubicExt.ext <;>
        simp only [Pi.smul_apply, RingHom.id_apply, CubicExt.smulK_p0, CubicExt.smulK_p1,
          CubicExt.smulK_p2, D.partialH.map_smul, smul_add, smul_neg, mul_smul_comm]
    | some i =>
      apply CubicExt.ext <;>
        simp only [Pi.smul_apply, RingHom.id_apply, CubicExt.smulK_p0, CubicExt.smulK_p1,
          CubicExt.smulK_p2, (D.partialS i).map_smul]
  map_one_eq_zero' := by
    funext idx
    cases idx with
    | none =>
      apply CubicExt.ext <;>
        change _ = (0 : A) <;>
        simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2, Derivation.map_one_eq_zero]
    | some i =>
      apply CubicExt.ext <;>
        change _ = (0 : A) <;>
        simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2, Derivation.map_one_eq_zero]
  leibniz' x y := by
    funext idx
    cases idx with
    | none =>
      apply CubicExt.ext <;>
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2,
          CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
          map_sub, map_add, Derivation.leibniz, D.partialH_h] <;>
        ring
    | some i =>
      apply CubicExt.ext <;>
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2,
          CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
          map_sub, map_add, Derivation.leibniz, D.partialS_h] <;>
        ring

lemma cubicDeriv_uElem :
    D.cubicDeriv (CubicExt.uElem (h := h)) = Pi.single none 1 := by
  funext idx
  cases idx with
  | none =>
    apply CubicExt.ext <;>
      simp [cubicDeriv, CubicExt.uElem, CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2,
        Derivation.map_one_eq_zero]
  | some i =>
    apply CubicExt.ext <;>
      simp [cubicDeriv, CubicExt.uElem, CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2,
        Derivation.map_one_eq_zero]

lemma cubicDeriv_ofBase_s (i : Fin r) :
    D.cubicDeriv (CubicExt.ofBase (K := K) (h := h) (D.s i)) = Pi.single (some i) 1 := by
  funext idx
  cases idx with
  | none =>
    apply CubicExt.ext <;>
      simp [cubicDeriv, CubicExt.ofBase, CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2]
  | some j =>
    by_cases hji : j = i
    · subst hji
      apply CubicExt.ext <;>
        simp [cubicDeriv, CubicExt.ofBase, CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2]
    · apply CubicExt.ext <;>
        simp [cubicDeriv, CubicExt.ofBase, CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2, hji]

/-- Free `CubicExt h`-basis `{du, ds_0, …, ds_{r-1}}` of `Ω¹_{CubicExt h / K}`! -/
def cubicBasis :
    Module.Basis (Option (Fin r)) (CubicExt h) (KaehlerDifferential K (CubicExt h)) := by
  let fwd : KaehlerDifferential K (CubicExt h) →ₗ[CubicExt h] (Option (Fin r) → CubicExt h) :=
    D.cubicDeriv.liftKaehlerDifferential
  let bwd : (Option (Fin r) → CubicExt h) →ₗ[CubicExt h] KaehlerDifferential K (CubicExt h) :=
    { toFun := fun f =>
        f none • KaehlerDifferential.D K (CubicExt h) CubicExt.uElem +
          ∑ i : Fin r, f (some i) • KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (D.s i))
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun b f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum,
          smul_smul] }
  have hright : ∀ f, fwd (bwd f) = f := fun f => by
    funext idx
    simp only [bwd, fwd, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, map_sum,
      Derivation.liftKaehlerDifferential_comp_D, D.cubicDeriv_uElem, D.cubicDeriv_ofBase_s]
    cases idx with
    | none =>
      simp
    | some j =>
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Finset.sum_apply,
        Option.some.injEq, reduceCtorEq, ↓reduceIte, mul_zero, zero_add]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Ne.symm hij]
      · simp
  have hleft : ∀ ω, bwd (fwd ω) = ω := fun ω => by
    have hmem : ω ∈ Submodule.span (CubicExt h) (Set.range (KaehlerDifferential.D K (CubicExt h))) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨x, rfl⟩
      have hDofBase : ∀ a : A,
          KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (h := h) a) =
            (-(3 : CubicExt h) * CubicExt.uElem ^ 2 * CubicExt.ofBase (K := K) (D.partialH a)) •
              KaehlerDifferential.D K (CubicExt h) CubicExt.uElem +
            ∑ i : Fin r, CubicExt.ofBase (K := K) (D.partialS i a) •
              KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (D.s i)) := fun a => by
        have hkaeh := congrArg (kaehlerMap (CubicExt.ofBase (K := K) (h := h))) (D.D_eq_sum a)
        rw [kaehlerMap_D, map_add, kaehlerMap_smul, kaehlerMap_D, map_sum] at hkaeh
        simp_rw [kaehlerMap_smul, kaehlerMap_D] at hkaeh
        rw [hkaeh, D_ofBase_h (K := K) (h := h), smul_smul]
        congr 2
        ring
      have hDx : KaehlerDifferential.D K (CubicExt h) x =
          bwd (D.cubicDeriv x) := by
        conv_lhs => rw [CubicExt.mk_eq_decomp x]
        rw [map_add, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow]
        simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one, ← Nat.cast_smul_eq_nsmul (CubicExt h) 2,
          Nat.cast_ofNat]
        change KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) x.p0) +
          (CubicExt.ofBase (K := K) x.p1 • KaehlerDifferential.D K (CubicExt h) CubicExt.uElem +
            CubicExt.uElem • KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) x.p1)) +
          (CubicExt.ofBase (K := K) x.p2 • ((2 : CubicExt h) • CubicExt.uElem •
              KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) +
            CubicExt.uElem ^ 2 • KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) x.p2)) = _
        rw [hDofBase x.p0, hDofBase x.p1, hDofBase x.p2]
        have hu_coeff :
            -(3 : CubicExt h) * CubicExt.uElem ^ 2 * CubicExt.ofBase (K := K) (D.partialH x.p0) +
            CubicExt.ofBase (K := K) x.p1 +
            CubicExt.uElem * (-(3 : CubicExt h) * CubicExt.uElem ^ 2 * CubicExt.ofBase (K := K) (D.partialH x.p1)) +
            CubicExt.ofBase (K := K) x.p2 * (2 * CubicExt.uElem) +
            CubicExt.uElem ^ 2 * (-(3 : CubicExt h) * CubicExt.uElem ^ 2 * CubicExt.ofBase (K := K) (D.partialH x.p2)) =
            D.cubicDeriv x none := by
          apply CubicExt.ext <;>
            simp [cubicDeriv, CubicExt.ofBase, CubicExt.uElem, pow_two,
              CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2,
              CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
              CubicExt.neg_p0, CubicExt.neg_p1, CubicExt.neg_p2,
              CubicExt.ofNat_p0, CubicExt.ofNat_p1, CubicExt.ofNat_p2] <;> ring
        have hs_coeff : ∀ i : Fin r,
            CubicExt.ofBase (K := K) (D.partialS i x.p0) +
            CubicExt.uElem * CubicExt.ofBase (K := K) (D.partialS i x.p1) +
            CubicExt.uElem ^ 2 * CubicExt.ofBase (K := K) (D.partialS i x.p2) =
            D.cubicDeriv x (some i) := fun i => by
          apply CubicExt.ext <;>
            simp [cubicDeriv, CubicExt.ofBase, CubicExt.uElem, pow_two,
              CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2,
              CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2]
        simp only [bwd, LinearMap.coe_mk, AddHom.coe_mk, smul_add, Finset.smul_sum, smul_smul]
        rw [← hu_coeff]
        simp_rw [← hs_coeff, add_smul, Finset.sum_add_distrib]
        abel
      dsimp only [fwd]
      rw [Derivation.liftKaehlerDifferential_comp_D]
      exact hDx.symm
    · simp
    · intro u v _ _ hu hv; rw [map_add, map_add, hu, hv]
    · intro b u _ hu; rw [map_smul, map_smul, hu]
  exact Module.Basis.ofEquivFun
    (LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft))

lemma cubicBasis_repr_apply (ω : KaehlerDifferential K (CubicExt h)) (idx : Option (Fin r)) :
    D.cubicBasis.repr ω idx = D.cubicDeriv.liftKaehlerDifferential ω idx := by
  simp [cubicBasis]

@[simp] lemma cubicBasis_none :
    D.cubicBasis none = KaehlerDifferential.D K (CubicExt h) CubicExt.uElem := by
  apply D.cubicBasis.repr.injective
  apply Finsupp.ext; intro idx
  rw [D.cubicBasis.repr_self, D.cubicBasis_repr_apply, Derivation.liftKaehlerDifferential_comp_D,
      D.cubicDeriv_uElem, Pi.single_apply, Finsupp.single_apply]
  by_cases h : none = idx
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp] lemma cubicBasis_some (i : Fin r) :
    D.cubicBasis (some i) = KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (D.s i)) := by
  apply D.cubicBasis.repr.injective
  apply Finsupp.ext; intro idx
  rw [D.cubicBasis.repr_self, D.cubicBasis_repr_apply, Derivation.liftKaehlerDifferential_comp_D,
      D.cubicDeriv_ofBase_s, Pi.single_apply, Finsupp.single_apply]
  by_cases h : some i = idx
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Dual `CubicExt h`-linear functional `φ_u : Ω¹_{B/K} →ₗ[B] B` with `φ_u(du) = 1`, `φ_u(ds_i) = 0`. -/
def coordU : KaehlerDifferential K (CubicExt h) →ₗ[CubicExt h] CubicExt h :=
  D.cubicBasis.coord none

@[simp] lemma coordU_du :
    D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) = 1 := by
  rw [coordU, ← D.cubicBasis_none, D.cubicBasis.coord_apply, D.cubicBasis.repr_self,
      Finsupp.single_eq_same]

@[simp] lemma coordU_ds (i : Fin r) :
    D.coordU (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (D.s i))) = 0 := by
  rw [coordU, ← D.cubicBasis_some i, D.cubicBasis.coord_apply, D.cubicBasis.repr_self,
      Finsupp.single_eq_of_ne (by simp)]

lemma coordU_D_ofBase (a : A) :
    D.coordU (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (h := h) a)) =
      -(3 : CubicExt h) * CubicExt.uElem ^ 2 * CubicExt.ofBase (K := K) (D.partialH a) := by
  rw [coordU, D.cubicBasis.coord_apply, D.cubicBasis_repr_apply,
      Derivation.liftKaehlerDifferential_comp_D]
  apply CubicExt.ext <;>
    simp [cubicDeriv, CubicExt.ofBase, CubicExt.uElem, pow_two,
      CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
      CubicExt.neg_p0, CubicExt.neg_p1, CubicExt.neg_p2,
      CubicExt.ofNat_p0, CubicExt.ofNat_p1, CubicExt.ofNat_p2]

/-- Pushforward of `SmoothCoordData` along any localization `f : A →ₐ[K] A'` (`IsLocalization M A'`). -/
def localize {A' : Type u} [CommRing A'] [Algebra K A']
    (M : Submonoid A) (f : A →ₐ[K] A')
    (hL : @IsLocalization A _ M A' _ f.toRingHom.toAlgebra) :
    SmoothCoordData K A' (f h) r := by
  letI : Algebra A A' := f.toRingHom.toAlgebra
  haveI : IsScalarTower K A A' := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  haveI : IsLocalization M A' := hL
  haveI : Algebra.FormallyEtale A A' := Algebra.FormallyEtale.of_isLocalization (Rₘ := A') M
  let e : A' ⊗[A] KaehlerDifferential K A ≃ₗ[A'] KaehlerDifferential K A' :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A A'
  let b' : Module.Basis (Option (Fin r)) A' (KaehlerDifferential K A') :=
    (D.basis.baseChange A').map e
  refine {
    s := fun i => f (D.s i)
    basis := b'
    basis_none := by
      simp only [b', Module.Basis.map_apply, Module.Basis.baseChange_apply, D.basis_none, e,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
      rfl
    basis_some := fun i => by
      simp only [b', Module.Basis.map_apply, Module.Basis.baseChange_apply, D.basis_some, e,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
      rfl }

end SmoothCoordData

end AffineHomotopy

/-- Bundled bijectivity of `smoothTrFwd` on any smooth chart. -/
structure SmoothTrProp : Prop where
  smoothTrFwd_bijective :
    ∀ {K : Type u} [Field K] [CharZero K]
      {A : Type u} [CommRing A] [Algebra K A] {h : A} {r : ℕ}
      (_D : SmoothCoordData K A h r) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ),
      Function.Bijective (smoothTrFwd (K := K) (A := A) (h := h) ζ hζ p)

/-- Bundled affine cyclic-cover pole-order quasi-isomorphism theorem. -/
structure AffinePoleQIProp : Prop where
  affine_cyclic_pole_isQuasiIso :
    ∀ {K : Type u} [Field K] [CharZero K]
      {A Ah : Type u} [CommRing A] [CommRing Ah] [Algebra K A] [Algebra K Ah]
      {h : A} {r : ℕ} (_D : SmoothCoordData K A h r)
      (f : A →ₐ[K] Ah) (_hLoc : @IsLocalization.Away A _ h Ah _ f.toRingHom.toAlgebra)
      (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
      (_hreg : ∀ a : A, h * a = 0 → a = 0),
      (eigenChainMap
        (ωC := deckDeRhamChain (K := K) (h := h) ζ hζ)
        (ωD := deckDeRhamChain (K := K) (h := f h) ζ hζ)
        (deRhamComplexMap (CubicExt.map (h := h) f))
        (by
          dsimp only [deckDeRhamChain]
          rw [← deRhamComplexMap_comp, ← deRhamComplexMap_comp]
          congr 1; apply AlgHom.ext; intro x; apply CubicExt.ext <;> simp [CubicExt.map, CubicExt.deckAut])
        ζ).IsQuasiIso

end FptCyclicHomotopy


