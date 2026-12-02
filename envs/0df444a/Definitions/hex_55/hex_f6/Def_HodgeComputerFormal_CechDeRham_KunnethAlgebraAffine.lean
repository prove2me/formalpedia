-- Prove2me | Definitions.hex_55.hex_f6.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebraAffine
-- name    : HodgeComputerFormal_CechDeRham_KunnethAlgebraAffine
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:15:11.138824+00:00
-- url     : https://prove2.me/theorems/55f618f2-572f-5c76-ba4e-636202df8085
-- title:
--   KunnethAlgebraAffine: Affine Algebraic de Rham Künneth Chain Map
-- statement:
--   Defines `deRhamTensorMapFun`, the chain map
--   `deRhamTensorMap : tensorComplex (deRhamComplex K A) (deRhamComplex K B) → deRhamComplex K P`,
--   and the bundled bijectivity / quasi-isomorphism statement `KunnethAlgebraAffineBundle`.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethAlgebra.lean

import Definitions.hex_5c.hex_08.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebra1

/-!
# KunnethAlgebraAffine: Affine Algebraic de Rham Künneth Chain Map

Defines `deRhamTensorMapFun`, the chain map
`deRhamTensorMap : tensorComplex (deRhamComplex K A) (deRhamComplex K B) → deRhamComplex K P`,
and the bundled bijectivity / quasi-isomorphism statement `KunnethAlgebraAffineBundle`.
-/

set_option autoImplicit false

noncomputable section

open TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section AffineDeRhamKunnethDef

variable (K : Type u) [CommRing K]

def deRhamCast {A : Type u} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ} (h : p₁ = p₂) :
    deRhamModule K A p₁ →ₗ[K] deRhamModule K A p₂ where
  toFun ω := ⟨ω.1, h ▸ ω.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma deRhamCast_coe {A : Type u} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ} (h : p₁ = p₂)
    (ω : deRhamModule K A p₁) : (deRhamCast K h ω).1 = ω.1 := rfl

/-- Degree-`(p, q)` wedge-product linear piece for `deRhamTensorMapFun`. -/
def deRhamTensorPiece {A B P : Type u} [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P) (p q n : ℕ) (h : p + q = n) :
    deRhamModule K A p ⊗[K] deRhamModule K B q →ₗ[K] deRhamModule K P n :=
  TensorProduct.lift
    (LinearMap.mk₂ K
      (fun (α : deRhamModule K A p) (β : deRhamModule K B q) =>
        deRhamCast K h (deRhamWedge K P p q (deRhamMap f p α) (deRhamMap g q β)))
      (fun _ _ _ => by rw [LinearMap.map_add, LinearMap.map_add, LinearMap.add_apply, LinearMap.map_add])
      (fun _ _ _ => by
        apply Subtype.ext
        rw [deRhamCast_coe, deRhamWedge_coe, deRhamMap_coe, deRhamMap_coe,
            Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, deRhamCast_coe,
            deRhamWedge_coe, deRhamMap_coe, deRhamMap_coe, map_smul, smul_mul_assoc])
      (fun _ _ _ => by rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add])
      (fun _ _ _ => by
        apply Subtype.ext
        rw [deRhamCast_coe, deRhamWedge_coe, deRhamMap_coe, deRhamMap_coe,
            Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, deRhamCast_coe,
            deRhamWedge_coe, deRhamMap_coe, deRhamMap_coe, map_smul, mul_smul_comm]))

/-- Degree-`n` wedge-product linear map `(Ω•_{A/K} ⊗_K Ω•_{B/K})^n →ₗ[K] Ω^n_{P/K}` induced by
any `K`-algebra homomorphisms `f : A →ₐ[K] P`, `g : B →ₐ[K] P`. -/
def deRhamTensorMapFun {A B P : Type u} [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P) (n : ℕ) :
    (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj n →ₗ[K]
      deRhamModule K P n where
  toFun z :=
    ∑ p : Fin (n + 1),
      deRhamTensorPiece K f g p.1 (n - p.1) n (by omega) (z p.1 (n - p.1) ⟨by omega⟩)
  map_add' z₁ z₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ =>
      LinearMap.map_add (deRhamTensorPiece K f g p.1 (n - p.1) n (by omega)) _ _
  map_smul' r z := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ =>
      LinearMap.map_smul (deRhamTensorPiece K f g p.1 (n - p.1) n (by omega)) r _

private def deRhamPairAlg {A B P : Type u} [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P) (p q : ℕ) :
    deRhamModule K A p ⊗[K] deRhamModule K B q →ₗ[K] DeRhamAlg K P :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun α β => deRhamAlgMap f α.1 * deRhamAlgMap g β.1)
    (fun _ _ _ => by rw [Submodule.coe_add, map_add, add_mul])
    (fun _ _ _ => by rw [Submodule.coe_smul_of_tower, map_smul, smul_mul_assoc])
    (fun _ _ _ => by rw [Submodule.coe_add, map_add, mul_add])
    (fun _ _ _ => by rw [Submodule.coe_smul_of_tower, map_smul, mul_smul_comm]))

private lemma deRhamTensorMapFun_coe {A B P : Type u} [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P) (k : ℕ)
    (w : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj k) :
    (deRhamTensorMapFun K f g k w).1 =
      ∑ p : Fin (k + 1), deRhamPairAlg K f g p.1 (k - p.1) (w p.1 (k - p.1) ⟨by omega⟩) := by
  change (⋀[P]^k (KaehlerDifferential K P)).subtype (∑ p : Fin (k + 1), _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨v, hv⟩ : ∃ v : deRhamModule K A p.1 ⊗[K] deRhamModule K B (k - p.1),
      v = w p.1 (k - p.1) ⟨by omega⟩ := ⟨_, rfl⟩
  rw [← hv]; clear hv
  induction v using TensorProduct.inductionOn with
  | tmul α β => rfl
  | add v₁ v₂ h1 h2 => rw [map_add, map_add, map_add, h1, h2]

private lemma deRhamTotalDiff_pairAlg {A B P : Type u} [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P) (p q : ℕ)
    (v : deRhamModule K A p ⊗[K] deRhamModule K B q) :
    deRhamTotalDiff K P (deRhamPairAlg K f g p q v) =
      deRhamPairAlg K f g (p + 1) q ((deRhamDiff K A p).rTensor _ v) +
      (-1 : ℤ) ^ p • deRhamPairAlg K f g p (q + 1) ((deRhamDiff K B q).lTensor _ v) := by
  induction v using TensorProduct.inductionOn with
  | tmul α β =>
    change deRhamTotalDiff K P (deRhamAlgMap f α.1 * deRhamAlgMap g β.1) =
      deRhamAlgMap f (deRhamDiff K A p α).1 * deRhamAlgMap g β.1 +
      (-1 : ℤ) ^ p • (deRhamAlgMap f α.1 * deRhamAlgMap g (deRhamDiff K B q β).1)
    rw [deRhamTotalDiff_mul, deRhamParity_mem_exteriorPower K P (deRhamAlgMap_mem_exteriorPower f α.2),
        smul_mul_assoc, deRhamDiff_coe, deRhamDiff_coe, deRhamAlgMap_totalDiff, deRhamAlgMap_totalDiff]
  | add v₁ v₂ h1 h2 =>
    rw [map_add, map_add, map_add, map_add, map_add, map_add, smul_add, h1, h2]; abel

private lemma deRhamTensorMap_comm_nat {A B P : Type u} [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P) (m : ℕ)
    (z : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj m) :
    deRhamDiff K P m (deRhamTensorMapFun K f g m z) =
      deRhamTensorMapFun K f g (m + 1)
        ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z) := by
  apply Subtype.ext
  let pairAlg := deRhamPairAlg K f g
  rw [deRhamDiff_coe, deRhamTensorMapFun_coe K f g m z, deRhamTensorMapFun_coe K f g (m + 1), map_sum]
  have hL_sum : ∑ p : Fin (m + 1), deRhamTotalDiff K P (pairAlg p.1 (m - p.1) (z p.1 (m - p.1) ⟨by omega⟩)) =
      (∑ p : Fin (m + 1), pairAlg (p.1 + 1) (m - p.1)
          ((deRhamDiff K A p.1).rTensor _ (z p.1 (m - p.1) ⟨by omega⟩))) +
      (∑ p : Fin (m + 1), (-1 : ℤ) ^ p.1 • pairAlg p.1 ((m - p.1) + 1)
          ((deRhamDiff K B (m - p.1)).lTensor _ (z p.1 (m - p.1) ⟨by omega⟩))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => deRhamTotalDiff_pairAlg K f g p.1 (m - p.1) _
  rw [hL_sum]
  have hR_split : ∀ (F : Fin (m + 2) → DeRhamAlg K P),
      ∑ p : Fin (m + 2), F p = F 0 + ∑ p : Fin (m + 1), F p.succ := fun F =>
    Fin.sum_univ_succ F
  rw [hR_split]
  have hR0 : pairAlg 0 (m + 1) ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z 0 (m + 1) ⟨by omega⟩) =
      (-1 : ℤ) ^ (0 : ℕ) • pairAlg 0 (m + 1)
        ((deRhamDiff K B m).lTensor _ (z 0 m ⟨by omega⟩)) := by
    rw [KBicomplex.totD_zero_succ, pow_zero, one_zsmul]; rfl
  have hR_succ : ∑ p : Fin (m + 1),
      pairAlg (p.1 + 1) (m - p.1)
        ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩) =
      (∑ p : Fin (m + 1), pairAlg (p.1 + 1) (m - p.1)
          ((deRhamDiff K A p.1).rTensor _ (z p.1 (m - p.1) ⟨by omega⟩))) +
      (∑ p : Fin m, (-1 : ℤ) ^ (p.1 + 1) • pairAlg (p.1 + 1) ((m - (p.1 + 1)) + 1)
          ((deRhamDiff K B (m - (p.1 + 1))).lTensor _ (z (p.1 + 1) (m - (p.1 + 1)) ⟨by omega⟩))) := by
    rw [Fin.sum_univ_castSucc (f := fun p : Fin (m + 1) =>
      pairAlg (p.1 + 1) (m - p.1)
        ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩))]
    rw [Fin.sum_univ_castSucc (f := fun p : Fin (m + 1) =>
      pairAlg (p.1 + 1) (m - p.1)
        ((deRhamDiff K A p.1).rTensor _ (z p.1 (m - p.1) ⟨by omega⟩)))]
    have hlast : pairAlg (m + 1) (m - m)
        ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (m + 1) (m - m) ⟨by omega⟩) =
        pairAlg (m + 1) (m - m) ((deRhamDiff K A m).rTensor _ (z m (m - m) ⟨by omega⟩)) := by
      have h0 : m - m = 0 := Nat.sub_self m
      have haux : ∀ (q' : ℕ) (hq : q' = 0) (hh : PLift ((m + 1) + q' = m + 1)),
          pairAlg (m + 1) q' ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (m + 1) q' hh) =
          pairAlg (m + 1) q' ((deRhamDiff K A m).rTensor _ (z m q' ⟨by have := hh.down; omega⟩)) := by
        intro q' hq hh; subst hq; rw [KBicomplex.totD_succ_zero]; rfl
      exact haux (m - m) h0 _
    have hmid : ∑ p : Fin m, pairAlg (p.1 + 1) (m - p.1)
        ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩) =
        (∑ p : Fin m, pairAlg (p.1 + 1) (m - p.1)
          ((deRhamDiff K A p.1).rTensor _ (z p.1 (m - p.1) ⟨by omega⟩))) +
        (∑ p : Fin m, (-1 : ℤ) ^ (p.1 + 1) • pairAlg (p.1 + 1) ((m - (p.1 + 1)) + 1)
          ((deRhamDiff K B (m - (p.1 + 1))).lTensor _ (z (p.1 + 1) (m - (p.1 + 1)) ⟨by omega⟩))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hq : m - p.1 = (m - (p.1 + 1)) + 1 := by omega
      have haux : ∀ (q' : ℕ) (hq' : q' = (m - (p.1 + 1)) + 1) (hh : PLift ((p.1 + 1) + q' = m + 1)),
          pairAlg (p.1 + 1) q' ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (p.1 + 1) q' hh) =
          pairAlg (p.1 + 1) q' ((deRhamDiff K A p.1).rTensor _ (z p.1 q' ⟨by have := hh.down; omega⟩)) +
          (-1 : ℤ) ^ (p.1 + 1) • pairAlg (p.1 + 1) ((m - (p.1 + 1)) + 1)
            ((deRhamDiff K B (m - (p.1 + 1))).lTensor _ (z (p.1 + 1) (m - (p.1 + 1)) ⟨by omega⟩)) := by
        intro q' hq' hh; subst hq'
        rw [KBicomplex.totD_succ_succ]
        change pairAlg (p.1 + 1) (m - (p.1 + 1) + 1)
          (((deRhamDiff K A p.1).rTensor (deRhamModule K B (m - (p.1 + 1) + 1))
              (z p.1 (m - (p.1 + 1) + 1) ⟨by omega⟩)) +
           (-1 : ℤ) ^ (p.1 + 1) • ((deRhamDiff K B (m - (p.1 + 1))).lTensor (deRhamModule K A (p.1 + 1))
              (z (p.1 + 1) (m - (p.1 + 1)) ⟨by omega⟩))) = _
        rw [map_add, map_zsmul]
      exact haux (m - p.1) hq _
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hmid, hlast]; abel
  have hV_split : ∑ p : Fin (m + 1), (-1 : ℤ) ^ p.1 • pairAlg p.1 ((m - p.1) + 1)
      ((deRhamDiff K B (m - p.1)).lTensor _ (z p.1 (m - p.1) ⟨by omega⟩)) =
      (-1 : ℤ) ^ (0 : ℕ) • pairAlg 0 (m + 1) ((deRhamDiff K B m).lTensor _ (z 0 m ⟨by omega⟩)) +
      ∑ p : Fin m, (-1 : ℤ) ^ (p.1 + 1) • pairAlg (p.1 + 1) ((m - (p.1 + 1)) + 1)
        ((deRhamDiff K B (m - (p.1 + 1))).lTensor _ (z (p.1 + 1) (m - (p.1 + 1)) ⟨by omega⟩)) :=
    Fin.sum_univ_succ _
  have hRHS_eq : ∑ p : Fin (m + 1),
      pairAlg (p.succ.1) ((m + 1) - p.succ.1)
        ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z p.succ.1 ((m + 1) - p.succ.1) ⟨by omega⟩) =
      ∑ p : Fin (m + 1),
      pairAlg (p.1 + 1) (m - p.1)
        ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsub : (m + 1) - (p.1 + 1) = m - p.1 := Nat.add_sub_add_right m 1 p.1
    have haux : ∀ (q' : ℕ) (hq' : q' = m - p.1) (hh : PLift ((p.1 + 1) + q' = m + 1)),
        pairAlg (p.1 + 1) q' ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (p.1 + 1) q' hh) =
        pairAlg (p.1 + 1) (m - p.1)
          ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z (p.1 + 1) (m - p.1) ⟨by omega⟩) := by
      intro q' hq' hh; subst hq'; rfl
    exact haux ((m + 1) - (p.1 + 1)) hsub _
  rw [hRHS_eq, hR_succ, hV_split]
  change _ = pairAlg 0 (m + 1) ((tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totD m z 0 (m + 1) ⟨by omega⟩) + _
  rw [hR0]; abel

/-- Chain map `deRhamTensorMap : Ω•_{A/K} ⊗_K Ω•_{B/K} → Ω•_{P/K}` induced by `f : A →ₐ[K] P`
and `g : B →ₐ[K] P`. -/
def deRhamTensorMap {A B P : Type u} [CommRing A] [CommRing B] [CommRing P]
    [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P) :
    KChainMap (tensorComplex (deRhamComplex K A) (deRhamComplex K B)) (deRhamComplex K P) where
  f n := match n with
    | Int.ofNat m => deRhamTensorMapFun K f g m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.negSucc 0 => LinearMap.ext fun _ => by
        change (0 : deRhamModule K P 0) = deRhamTensorMapFun K f g 0 0
        exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl
    | Int.ofNat m => LinearMap.ext fun z => deRhamTensorMap_comm_nat K f g m z

end AffineDeRhamKunnethDef

/-- Bundled affine algebraic de Rham Künneth bijectivity and quasi-isomorphism. -/
structure KunnethAlgebraAffineBundle : Prop where
  deRhamTensorMap_bijective : ∀ (K : Type u) [CommRing K] {A B P : Type u}
    [CommRing A] [CommRing B] [CommRing P] [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P),
    Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)) →
    ∀ n : ℕ, Function.Bijective (deRhamTensorMapFun K f g n)
  deRhamTensorMap_isQuasiIso : ∀ (K : Type u) [CommRing K] {A B P : Type u}
    [CommRing A] [CommRing B] [CommRing P] [Algebra K A] [Algebra K B] [Algebra K P]
    (f : A →ₐ[K] P) (g : B →ₐ[K] P),
    Function.Bijective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)) →
    (deRhamTensorMap K f g).IsQuasiIso

end HodgeComputer.CechDeRham


