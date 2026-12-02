-- Prove2me | Definitions.hex_19.hex_5b.Def_HodgeComputerFormal_CechDeRham_KunnethCup
-- name    : HodgeComputerFormal_CechDeRham_KunnethCup
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:16:17.30126+00:00
-- url     : https://prove2.me/theorems/195bc521-7d11-5692-a3d2-ae4c3cb3840d
-- title:
--   KunnethCup: Čech–de Rham Cup Product as a Chain Map on the Tensor Complex
-- statement:
--   Defines `cechTotCast`, `cechTotEmb`, `cechCupPair`, `cechCupChainMap`, and the bundled
--   pullback-naturality and augmentation-compatibility laws `KunnethCupBundle`.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethCup.lean

import Definitions.hex_5c.hex_08.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebra1
import Definitions.hex_55.hex_f6.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebraAffine
import Definitions.hex_68.hex_de.Def_HodgeComputerFormal_CechDeRham_OperationsCup

/-!
# KunnethCup: Čech–de Rham Cup Product as a Chain Map on the Tensor Complex

Defines `cechTotCast`, `cechTotEmb`, `cechCupPair`, `cechCupChainMap`, and the bundled
pullback-naturality and augmentation-compatibility laws `KunnethCupBundle`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section CupChainMap

variable {K : Type u} [CommRing K]

/-- Degree transport on total cochains of a bicomplex along `a = b` (`PLift` reindexing). -/
def cechTotCast (B : KBicomplex.{u, u} K) {a b : ℕ} (hab : a = b) :
    B.totObj a ≃ₗ[K] B.totObj b where
  toFun x p q h := x p q ⟨h.down.trans hab.symm⟩
  invFun x p q h := x p q ⟨h.down.trans hab⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extension by zero of a total cochain to the all-bidegree product `∀ p q, B.obj p q`. -/
def cechTotEmb (B : KBicomplex.{u, u} K) (n : ℕ) :
    B.totObj n →ₗ[K] ∀ p q : ℕ, B.obj p q where
  toFun x p q := if h : p + q = n then x p q ⟨h⟩ else 0
  map_add' x y := by
    funext p q
    by_cases h : p + q = n
    · simp only [h, dite_true, Pi.add_apply]
    · simp only [h, dite_false, Pi.add_apply, add_zero]
  map_smul' r x := by
    funext p q
    by_cases h : p + q = n
    · simp only [h, dite_true, Pi.smul_apply, RingHom.id_apply]
    · simp only [h, dite_false, Pi.smul_apply, RingHom.id_apply, smul_zero]

lemma cechTotEmb_injective (B : KBicomplex.{u, u} K) (n : ℕ) :
    Function.Injective (cechTotEmb B n) := by
  intro x y hxy
  funext p q h
  have h1 := congrFun (congrFun hxy p) q
  change (if h' : p + q = n then x p q ⟨h'⟩ else 0) = (if h' : p + q = n then y p q ⟨h'⟩ else 0)
    at h1
  simp only [h.down, ↓reduceDIte] at h1
  exact h1

lemma cechTotEmb_cast (B : KBicomplex.{u, u} K) {a b : ℕ} (hab : a = b) (x : B.totObj a) :
    cechTotEmb B b (cechTotCast B hab x) = cechTotEmb B a x := by
  subst hab; rfl

lemma totD_cechTotCast (B : KBicomplex.{u, u} K) {a b : ℕ} (hab : a = b) (x : B.totObj a) :
    B.totD b (cechTotCast B hab x) = cechTotCast B (by omega : a + 1 = b + 1) (B.totD a x) := by
  subst hab; rfl

/-- Combinatorial splitting of `∑ₐ P a (m + 1 - a) ((totD z) a (m + 1 - a))` into its horizontal
and vertical parts (the reindexing behind the Leibniz rule for a degree-wise sum of pairings). -/
private lemma sum_totD_split (TB : KBicomplex.{u, u} K) {M : Type u} [AddCommGroup M] [Module K M]
    (P : ∀ a b : ℕ, TB.obj a b →ₗ[K] M) (m : ℕ) (z : TB.totObj m) :
    (∑ a : Fin (m + 1), P (a.1 + 1) (m - a.1) (TB.dH a.1 (m - a.1) (z a.1 (m - a.1) ⟨by omega⟩))) +
      (∑ a : Fin (m + 1), (-1 : ℤ) ^ a.1 •
        P a.1 (m - a.1 + 1) (TB.dV a.1 (m - a.1) (z a.1 (m - a.1) ⟨by omega⟩))) =
    ∑ a : Fin (m + 1 + 1), P a.1 (m + 1 - a.1) (TB.totD m z a.1 (m + 1 - a.1) ⟨by omega⟩) := by
  rw [Fin.sum_univ_succ (n := m + 1)]
  have hR0 : P 0 (m + 1) (TB.totD m z 0 (m + 1) ⟨by omega⟩) =
      (-1 : ℤ) ^ (0 : ℕ) • P 0 (m + 1) (TB.dV 0 m (z 0 m ⟨by omega⟩)) := by
    rw [KBicomplex.totD_zero_succ, pow_zero, one_zsmul]
  have hR_succ : ∑ p : Fin (m + 1),
      P (p.1 + 1) (m - p.1) (TB.totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩) =
      (∑ p : Fin (m + 1), P (p.1 + 1) (m - p.1) (TB.dH p.1 (m - p.1) (z p.1 (m - p.1) ⟨by omega⟩))) +
      (∑ p : Fin m, (-1 : ℤ) ^ (p.1 + 1) • P (p.1 + 1) ((m - (p.1 + 1)) + 1)
          (TB.dV (p.1 + 1) (m - (p.1 + 1)) (z (p.1 + 1) (m - (p.1 + 1)) ⟨by omega⟩))) := by
    rw [Fin.sum_univ_castSucc (f := fun p : Fin (m + 1) =>
      P (p.1 + 1) (m - p.1) (TB.totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩))]
    rw [Fin.sum_univ_castSucc (f := fun p : Fin (m + 1) =>
      P (p.1 + 1) (m - p.1) (TB.dH p.1 (m - p.1) (z p.1 (m - p.1) ⟨by omega⟩)))]
    have hlast : P (m + 1) (m - m) (TB.totD m z (m + 1) (m - m) ⟨by omega⟩) =
        P (m + 1) (m - m) (TB.dH m (m - m) (z m (m - m) ⟨by omega⟩)) := by
      have haux : ∀ (q' : ℕ) (hq : q' = 0) (hh : PLift ((m + 1) + q' = m + 1)),
          P (m + 1) q' (TB.totD m z (m + 1) q' hh) =
          P (m + 1) q' (TB.dH m q' (z m q' ⟨by have := hh.down; omega⟩)) := by
        intro q' hq hh; subst hq; rw [KBicomplex.totD_succ_zero]
      exact haux (m - m) (Nat.sub_self m) _
    have hmid : ∑ p : Fin m, P (p.1 + 1) (m - p.1)
        (TB.totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩) =
        (∑ p : Fin m, P (p.1 + 1) (m - p.1) (TB.dH p.1 (m - p.1) (z p.1 (m - p.1) ⟨by omega⟩))) +
        (∑ p : Fin m, (-1 : ℤ) ^ (p.1 + 1) • P (p.1 + 1) ((m - (p.1 + 1)) + 1)
          (TB.dV (p.1 + 1) (m - (p.1 + 1)) (z (p.1 + 1) (m - (p.1 + 1)) ⟨by omega⟩))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hq : m - p.1 = (m - (p.1 + 1)) + 1 := by omega
      have haux : ∀ (q' : ℕ) (hq' : q' = (m - (p.1 + 1)) + 1)
          (hh : PLift ((p.1 + 1) + q' = m + 1)),
          P (p.1 + 1) q' (TB.totD m z (p.1 + 1) q' hh) =
          P (p.1 + 1) q' (TB.dH p.1 q' (z p.1 q' ⟨by have := hh.down; omega⟩)) +
          (-1 : ℤ) ^ (p.1 + 1) • P (p.1 + 1) ((m - (p.1 + 1)) + 1)
            (TB.dV (p.1 + 1) (m - (p.1 + 1)) (z (p.1 + 1) (m - (p.1 + 1)) ⟨by omega⟩)) := by
        intro q' hq' hh; subst hq'
        rw [KBicomplex.totD_succ_succ, map_add, map_zsmul]
      exact haux (m - p.1) hq _
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hmid, hlast]; abel
  have hV_split : ∑ p : Fin (m + 1), (-1 : ℤ) ^ p.1 • P p.1 ((m - p.1) + 1)
      (TB.dV p.1 (m - p.1) (z p.1 (m - p.1) ⟨by omega⟩)) =
      (-1 : ℤ) ^ (0 : ℕ) • P 0 (m + 1) (TB.dV 0 m (z 0 m ⟨by omega⟩)) +
      ∑ p : Fin m, (-1 : ℤ) ^ (p.1 + 1) • P (p.1 + 1) ((m - (p.1 + 1)) + 1)
        (TB.dV (p.1 + 1) (m - (p.1 + 1)) (z (p.1 + 1) (m - (p.1 + 1)) ⟨by omega⟩)) :=
    Fin.sum_univ_succ _
  have hRHS_eq : ∑ p : Fin (m + 1),
      P (p.succ.1) ((m + 1) - p.succ.1)
        (TB.totD m z p.succ.1 ((m + 1) - p.succ.1) ⟨by omega⟩) =
      ∑ p : Fin (m + 1),
        P (p.1 + 1) (m - p.1) (TB.totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsub : (m + 1) - (p.1 + 1) = m - p.1 := Nat.add_sub_add_right m 1 p.1
    have haux : ∀ (q' : ℕ) (hq' : q' = m - p.1) (hh : PLift ((p.1 + 1) + q' = m + 1)),
        P (p.1 + 1) q' (TB.totD m z (p.1 + 1) q' hh) =
        P (p.1 + 1) (m - p.1) (TB.totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩) := by
      intro q' hq' hh; subst hq'; rfl
    exact haux ((m + 1) - (p.1 + 1)) hsub _
  rw [hRHS_eq, hR_succ, hV_split]
  change _ = P 0 (m + 1) (TB.totD m z 0 (m + 1) ⟨by omega⟩) + _
  rw [hR0]; abel

variable {Z : Scheme.{u}} (sZ : Z ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover Z)

/-- Bidegree-`(a, b)` cup product on the tensor bicomplex of `cechDeRhamComplex sZ W`. -/
def cechCupPair (a b : ℕ) :
    (tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)).obj a b →ₗ[K]
      (cechDeRhamBicomplex sZ W).totObj (a + b) :=
  TensorProduct.lift (cechCup sZ W a b)

lemma cechCupPair_tmul (a b : ℕ) (x : (cechDeRhamComplex sZ W).obj (Int.ofNat a))
    (y : (cechDeRhamComplex sZ W).obj (Int.ofNat b)) :
    cechCupPair sZ W a b (x ⊗ₜ[K] y) = cechCup sZ W a b x y :=
  TensorProduct.lift.tmul _ _

/-- Graded Leibniz rule `cechCup_totD`, restated with the public degree cast `cechTotCast`. -/
lemma cechCup_totD' (a b : ℕ) (x : (cechDeRhamComplex sZ W).obj (Int.ofNat a))
    (y : (cechDeRhamComplex sZ W).obj (Int.ofNat b)) :
    (cechDeRhamBicomplex sZ W).totD (a + b) (cechCup sZ W a b x y) =
      cechTotCast (cechDeRhamBicomplex sZ W) (Nat.succ_add a b)
        (cechCup sZ W (a + 1) b ((cechDeRhamBicomplex sZ W).totD a x) y) +
      (-1 : ℤ) ^ a • cechCup sZ W a (b + 1) x ((cechDeRhamBicomplex sZ W).totD b y) :=
  cechCup_totD sZ W a b x y

/-- `cechCupPair` followed by extension by zero to all bidegrees. -/
def cechCupEmb (a b : ℕ) :
    (tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)).obj a b →ₗ[K]
      ∀ p q : ℕ, (cechDeRhamBicomplex sZ W).obj p q :=
  (cechTotEmb (cechDeRhamBicomplex sZ W) (a + b)).comp (cechCupPair sZ W a b)

private lemma cechCupEmb_totD (a b : ℕ)
    (v : (tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)).obj a b) :
    cechTotEmb (cechDeRhamBicomplex sZ W) (a + b + 1)
        ((cechDeRhamBicomplex sZ W).totD (a + b) (cechCupPair sZ W a b v)) =
      cechCupEmb sZ W (a + 1) b
          ((tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)).dH a b v) +
        (-1 : ℤ) ^ a • cechCupEmb sZ W a (b + 1)
          ((tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)).dV a b v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    change _ = cechCupEmb sZ W (a + 1) b
        (((cechDeRhamComplex sZ W).dNat a).rTensor _ (x ⊗ₜ[K] y)) +
      (-1 : ℤ) ^ a • cechCupEmb sZ W a (b + 1)
        (((cechDeRhamComplex sZ W).dNat b).lTensor _ (x ⊗ₜ[K] y))
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
    simp only [cechCupEmb, LinearMap.comp_apply]
    rw [cechCupPair_tmul, cechCupPair_tmul, cechCupPair_tmul, cechCup_totD', map_add, map_zsmul,
      cechTotEmb_cast]
    rfl
  | add v₁ v₂ h1 h2 =>
    rw [map_add, map_add, map_add, h1, h2]
    simp only [map_add, smul_add]
    abel

/-- Degree-`m` component of the cup-product chain map. -/
def cechCupChainMapFun (m : ℕ) :
    (tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)).totObj m →ₗ[K]
      (cechDeRhamBicomplex sZ W).totObj m where
  toFun z := ∑ a : Fin (m + 1),
    cechTotCast (cechDeRhamBicomplex sZ W) (show a.1 + (m - a.1) = m by omega)
      (cechCupPair sZ W a.1 (m - a.1) (z a.1 (m - a.1) ⟨by omega⟩))
  map_add' z₁ z₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_add, ← map_add]
    rfl
  map_smul' r z := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_smul, ← map_smul]
    rfl

private lemma cechTotEmb_cechCupChainMapFun (k : ℕ)
    (w : (tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)).totObj k) :
    cechTotEmb (cechDeRhamBicomplex sZ W) k (cechCupChainMapFun sZ W k w) =
      ∑ a : Fin (k + 1), cechCupEmb sZ W a.1 (k - a.1) (w a.1 (k - a.1) ⟨by omega⟩) := by
  change cechTotEmb (cechDeRhamBicomplex sZ W) k (∑ a : Fin (k + 1), _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cechTotEmb_cast]
  rfl

private lemma cechTotEmb_totD_cechCupChainMapFun (m : ℕ)
    (z : (tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)).totObj m) :
    cechTotEmb (cechDeRhamBicomplex sZ W) (m + 1)
        ((cechDeRhamBicomplex sZ W).totD m (cechCupChainMapFun sZ W m z)) =
      ∑ a : Fin (m + 1),
        (cechCupEmb sZ W (a.1 + 1) (m - a.1)
            ((tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)).dH a.1 (m - a.1)
              (z a.1 (m - a.1) ⟨by omega⟩)) +
          (-1 : ℤ) ^ a.1 • cechCupEmb sZ W a.1 (m - a.1 + 1)
            ((tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)).dV a.1 (m - a.1)
              (z a.1 (m - a.1) ⟨by omega⟩))) := by
  change cechTotEmb (cechDeRhamBicomplex sZ W) (m + 1)
    ((cechDeRhamBicomplex sZ W).totD m (∑ a : Fin (m + 1), _)) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [totD_cechTotCast, cechTotEmb_cast]
  exact cechCupEmb_totD sZ W a.1 (m - a.1) _

/-- **Cup product chain map** `cechDeRhamComplex ⊗ cechDeRhamComplex → cechDeRhamComplex`,
`z ↦ ∑ₐ cechCup a (m - a) (z a (m - a))` in degree `m`. -/
def cechCupChainMap :
    KChainMap (tensorComplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W))
      (cechDeRhamComplex sZ W) where
  f n := match n with
    | Int.ofNat m => cechCupChainMapFun sZ W m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.negSucc 0 => LinearMap.ext fun _ => by
        change (0 : (cechDeRhamBicomplex sZ W).totObj 0) = cechCupChainMapFun sZ W 0 0
        exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl
    | Int.ofNat m => LinearMap.ext fun
        (z : (tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)).totObj m) => by
        change (cechDeRhamBicomplex sZ W).totD m (cechCupChainMapFun sZ W m z) =
          cechCupChainMapFun sZ W (m + 1)
            ((tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)).totD m z)
        apply cechTotEmb_injective (cechDeRhamBicomplex sZ W) (m + 1)
        rw [cechTotEmb_totD_cechCupChainMapFun, cechTotEmb_cechCupChainMapFun,
          Finset.sum_add_distrib]
        exact sum_totD_split (tensorBicomplex (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W))
          (cechCupEmb sZ W) m z

end CupChainMap

/-- Bundled pullback naturality and augmentation compatibility of `cechCupChainMap`. -/
structure KunnethCupBundle : Prop where
  cechCupChainMap_pullback : ∀ {K : Type u} [CommRing K] {Z Z' : Scheme.{u}}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {sZ' : Z' ⟶ Spec (CommRingCat.of K)} {f : Z' ⟶ Z}
    (hf : f ≫ sZ = sZ') (W' : FinAffineCover Z') (W : FinAffineCover Z)
    (ρ : Fin W'.m → Fin W.m) (hρ : ∀ i, W'.open_ i ≤ f ⁻¹ᵁ W.open_ (ρ i)),
    (pullbackChainMap hf W' W ρ hρ).comp (cechCupChainMap sZ W) =
      (cechCupChainMap sZ' W').comp
        (tensorChainMap (pullbackChainMap hf W' W ρ hρ) (pullbackChainMap hf W' W ρ hρ))
  cechCupChainMap_aug : ∀ {K : Type u} [CommRing K] {Z : Scheme.{u}}
    (sZ : Z ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover Z),
    (cechCupChainMap sZ W).comp (tensorChainMap (cechDeRhamAug sZ W) (cechDeRhamAug sZ W)) =
      (cechDeRhamAug sZ W).comp
        (deRhamTensorMap K (AlgHom.id K (Sec sZ ⊤)) (AlgHom.id K (Sec sZ ⊤)))

end HodgeComputer.CechDeRham


