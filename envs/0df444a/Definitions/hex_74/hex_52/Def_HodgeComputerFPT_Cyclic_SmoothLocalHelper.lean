-- Prove2me | Definitions.hex_74.hex_52.Def_HodgeComputerFPT_Cyclic_SmoothLocalHelper
-- name    : HodgeComputerFPT_Cyclic_SmoothLocalHelper
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:01:59.414504+00:00
-- url     : https://prove2.me/theorems/7452bfc9-e3d1-5b8f-9dc4-7547aebe3c4c
-- title:
--   HodgeComputer definitions: Cyclic SmoothLocalHelper
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_Cyclic_SmoothLocalHelper` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_b6.hex_56.Def_HodgeComputerFPT_Cyclic_SmoothCoord

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section SmoothLocalHelperSec

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type u} [CommRing A] [Algebra K A] {h : A}

section SmoothLocalAnalysis

variable {r : ℕ} (D : SmoothCoordData K A h r)

lemma coordU_kaehlerMap_deckAut (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (α : KaehlerDifferential K (CubicExt h)) :
    D.coordU (kaehlerMap (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom α) =
      ζ • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) (D.coordU α) := by
  have hrep := (D.cubicBasis.sum_repr α).symm
  rw [hrep, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [kaehlerMap_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul,
      AlgEquiv.coe_toAlgHom]
  cases idx with
  | none =>
    rw [D.cubicBasis_none, kaehlerMap_D, AlgEquiv.coe_toAlgHom, CubicExt.deckAut_uElem,
        Derivation.map_smul, ← algebraMap_smul (CubicExt h) ζ, map_smul, algebraMap_smul,
        D.coordU_du, map_one, mul_one, mul_smul_comm, mul_one]
  | some i =>
    rw [D.cubicBasis_some i, kaehlerMap_D, AlgEquiv.coe_toAlgHom, CubicExt.deckAut_ofBase,
        D.coordU_ds i, map_zero, mul_zero, smul_zero]

lemma interiorContraction_deckDeRhamAlg (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : DeRhamAlg K (CubicExt h)) :
    interiorContraction D.coordU (deckDeRhamAlg ζ hζ x) =
      ζ • deckDeRhamAlg ζ hζ (interiorContraction D.coordU x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b =>
    rw [deckDeRhamAlg, deRhamAlgMap_algebraMap, interiorContraction_algebraMap,
        interiorContraction_algebraMap, map_zero, smul_zero]
  | ι ω =>
    rw [deckDeRhamAlg, deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι,
        coordU_kaehlerMap_deckAut D ζ hζ ω, ← algebraMap_smul (CubicExt h) ζ,
        Algebra.smul_def, map_mul, ← Algebra.smul_def, algebraMap_smul,
        deRhamAlgMap_algebraMap, AlgEquiv.coe_toAlgHom]
    exact algebraMap_smul (CubicExt h) ζ _
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, smul_add]
  | mul x y hx hy =>
    rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
        hx, hy, ← deckDeRhamAlg_parity, smul_mul_assoc, mul_smul_comm, smul_add]

lemma projKer_deckDeRhamAlg (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (x : DeRhamAlg K (CubicExt h)) :
    projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)
        (deckDeRhamAlg ζ hζ x) =
      deckDeRhamAlg ζ hζ
        (projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap b =>
    rw [deckDeRhamAlg, deRhamAlgMap_algebraMap, AlgHom.commutes, AlgHom.commutes,
        deRhamAlgMap_algebraMap]
  | ι ω =>
    rw [deckDeRhamAlg, deRhamAlgMap_ι, projKer_ι, projKer_ι, map_sub, map_smul,
        deRhamAlgMap_ι, map_sub, kaehlerMap_smul, coordU_kaehlerMap_deckAut D ζ hζ ω,
        kaehlerMap_D, AlgEquiv.coe_toAlgHom, CubicExt.deckAut_uElem,
        Derivation.map_smul, map_sub, map_smul]
    congr 1
    rw [← algebraMap_smul (CubicExt h) ζ ((CubicExt.deckAut ζ (zeta_cube hζ)) (D.coordU ω)),
        ← algebraMap_smul (CubicExt h) ζ (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem),
        LinearMap.map_smul, smul_smul, smul_eq_mul, mul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]

lemma lieDeriv_ιMulti_cubicBasis {p : ℕ} (idx : Fin p → Option (Fin r)) :
    lieDeriv D.coordU (ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx)) = 0 := by
  induction p with
  | zero =>
    have h1 : ExteriorAlgebra.ιMulti (CubicExt h) 0 (D.cubicBasis ∘ idx) =
        algebraMap (CubicExt h) (DeRhamAlg K (CubicExt h)) 1 := by
      simp [ExteriorAlgebra.ιMulti_apply]
    rw [h1, lieDeriv_algebraMap, Derivation.map_one_eq_zero, map_zero, map_zero]
  | succ k ih =>
    have hsucc : ExteriorAlgebra.ιMulti (CubicExt h) (k + 1) (D.cubicBasis ∘ idx) =
        ExteriorAlgebra.ι (CubicExt h) (D.cubicBasis (idx 0)) *
          ExteriorAlgebra.ιMulti (CubicExt h) k (D.cubicBasis ∘ Fin.tail idx) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    rw [hsucc, lieDeriv_mul, ih (Fin.tail idx), mul_zero, add_zero]
    have h0 : lieDeriv D.coordU (ExteriorAlgebra.ι (CubicExt h) (D.cubicBasis (idx 0))) = 0 := by
      cases hidx : idx 0 with
      | none =>
        rw [D.cubicBasis_none, lieDeriv_ι_D, D.coordU_du, Derivation.map_one_eq_zero, map_zero]
      | some i =>
        rw [D.cubicBasis_some i, lieDeriv_ι_D, D.coordU_ds i, map_zero, map_zero]
    rw [h0, zero_mul]

lemma deckDeRhamAlg_ιMulti_cubicBasis (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {p : ℕ} (idx : Fin p → Option (Fin r)) :
    (∀ k, idx k ≠ none) →
      deckDeRhamAlg ζ hζ (ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx)) =
        ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx) ∧
      projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)
          (ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx)) =
        ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx) := by
  induction p with
  | zero =>
    intro _
    have h1 : ExteriorAlgebra.ιMulti (CubicExt h) 0 (D.cubicBasis ∘ idx) = 1 := by
      simp [ExteriorAlgebra.ιMulti_apply]
    rw [h1, map_one, map_one]; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hne
    have hsucc : ExteriorAlgebra.ιMulti (CubicExt h) (k + 1) (D.cubicBasis ∘ idx) =
        ExteriorAlgebra.ι (CubicExt h) (D.cubicBasis (idx 0)) *
          ExteriorAlgebra.ιMulti (CubicExt h) k (D.cubicBasis ∘ Fin.tail idx) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    obtain ⟨ih1, ih2⟩ := ih (Fin.tail idx) (fun j => hne j.succ)
    obtain ⟨i, hi⟩ : ∃ i, idx 0 = some i := Option.ne_none_iff_exists'.mp (hne 0)
    rw [hsucc, hi, D.cubicBasis_some i, map_mul, map_mul, ih1, ih2,
        deckDeRhamAlg_D_ofBase ζ hζ (D.s i), projKer_ι, D.coordU_ds i, zero_smul, sub_zero]
    exact ⟨rfl, rfl⟩

lemma deckDeRhamAlg_ιMulti_cubicBasis_one_none (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {p : ℕ} (idx : Fin p → Option (Fin r)) (k0 : Fin p) (hk0 : idx k0 = none)
    (huniq : ∀ k, idx k = none → k = k0) :
    deckDeRhamAlg ζ hζ (ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx)) =
      ζ • ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx) ∧
    projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)
        (ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx)) = 0 ∧
    ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) *
        ExteriorAlgebra.ιMulti (CubicExt h) p (D.cubicBasis ∘ idx) = 0 := by
  induction p with
  | zero => exact Fin.elim0 k0
  | succ k ih =>
    have hsucc : ExteriorAlgebra.ιMulti (CubicExt h) (k + 1) (D.cubicBasis ∘ idx) =
        ExteriorAlgebra.ι (CubicExt h) (D.cubicBasis (idx 0)) *
          ExteriorAlgebra.ιMulti (CubicExt h) k (D.cubicBasis ∘ Fin.tail idx) := by
      simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
    cases k0 using Fin.cases with
    | zero =>
      -- `k0 = 0`: `idx 0 = none`, tail has no `none`
      have hne_tail : ∀ j : Fin k, Fin.tail idx j ≠ none := fun j hj =>
        Fin.succ_ne_zero j (huniq j.succ hj)
      obtain ⟨ht1, _⟩ := deckDeRhamAlg_ιMulti_cubicBasis D ζ hζ (Fin.tail idx) hne_tail
      rw [hsucc, hk0, D.cubicBasis_none]
      refine ⟨?_, ?_, ?_⟩
      · rw [map_mul, deckDeRhamAlg_du ζ hζ, ht1, smul_mul_assoc]
      · rw [map_mul, projKer_ι, D.coordU_du, one_smul, sub_self, map_zero, zero_mul]
      · rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    | succ j0 =>
      -- `k0 = j0.succ`: `idx 0 = some i`, tail has unique `none` at `j0`
      have h0ne : idx 0 ≠ none := fun h => (Fin.succ_ne_zero j0).symm (huniq 0 h)
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h0ne
      have htail_uniq : ∀ j : Fin k, Fin.tail idx j = none → j = j0 := fun j hj =>
        Fin.succ_injective _ (huniq j.succ hj)
      obtain ⟨ht1, ht2, ht3⟩ := ih (Fin.tail idx) j0 hk0 htail_uniq
      rw [hsucc, hi, D.cubicBasis_some i]
      refine ⟨?_, ?_, ?_⟩
      · rw [map_mul, deckDeRhamAlg_D_ofBase ζ hζ (D.s i), ht1, mul_smul_comm]
      · rw [map_mul, ht2, mul_zero]
      · rw [← mul_assoc]
        have hanti :
            ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) *
              ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (D.s i))) =
            -(ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (D.s i))) *
              ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)) := by
          have h1 := deRhamParity_mul_ι_comm K (CubicExt h)
            (ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem))
            (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (D.s i)))
          rw [deRhamParity_ι, neg_mul] at h1
          exact neg_eq_iff_eq_neg.mp h1
        rw [hanti, neg_mul, mul_assoc, ht3, mul_zero, neg_zero]

/-- **Master Lemma A:** For every `y ∈ ⋀[B]^p Ω¹_{B/K}` in the `ζ`-eigenspace,
`u • L_u(y) - Π_s(y)` is divisible by `h` in `⋀[B]^p Ω¹_{B/K}`! -/
lemma u_mul_lieDeriv_sub_projKer_mem_h (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) {y : DeRhamAlg K (CubicExt h)}
    (hy : y ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)))
    (heig : deckDeRhamAlg ζ hζ y = ζ • y) :
    ∃ z : DeRhamAlg K (CubicExt h),
      z ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)) ∧
      CubicExt.uElem (h := h) • lieDeriv D.coordU y -
        projKer D.coordU (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) y =
      CubicExt.ofBase (K := K) (h := h) h • z := by
  let B := CubicExt h
  let du := KaehlerDifferential.D K B CubicExt.uElem
  -- Helper scalar identities for `u * L_u(b)` in `B`:
  have hL_scalar : ∀ b : B,
      lieDeriv D.coordU (algebraMap B (DeRhamAlg K B) b) =
        algebraMap B (DeRhamAlg K B) (D.cubicDeriv b none) := fun b => by
    rw [lieDeriv_algebraMap, SmoothCoordData.coordU, D.cubicBasis.coord_apply, D.cubicBasis_repr_apply,
        Derivation.liftKaehlerDifferential_comp_D]
  have huL_p1 : ∀ a : A,
      CubicExt.uElem * D.cubicDeriv (⟨0, a, 0⟩ : B) none - (⟨0, a, 0⟩ : B) =
        CubicExt.ofBase (K := K) (h := h) h * ⟨0, 3 * D.partialH a, 0⟩ := fun a => by
    apply CubicExt.ext <;>
      simp [SmoothCoordData.cubicDeriv, CubicExt.uElem, CubicExt.ofBase,
        CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
        CubicExt.sub_p0, CubicExt.sub_p1, CubicExt.sub_p2]
    ring
  have huL_p0 : ∀ a : A,
      CubicExt.uElem * D.cubicDeriv (⟨a, 0, 0⟩ : B) none =
        CubicExt.ofBase (K := K) (h := h) h * ⟨3 * D.partialH a, 0, 0⟩ := fun a => by
    apply CubicExt.ext <;>
      simp [SmoothCoordData.cubicDeriv, CubicExt.uElem, CubicExt.ofBase,
        CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2]
  suffices hgen : ∀ x ∈ ⋀[B]^p (KaehlerDifferential K B),
      ∃ z : DeRhamAlg K B, z ∈ ⋀[B]^p (KaehlerDifferential K B) ∧
        CubicExt.uElem (h := h) • lieDeriv D.coordU (deckProjAlg ζ hζ ζ x) -
          projKer D.coordU du (deckProjAlg ζ hζ ζ x) =
        CubicExt.ofBase (K := K) (h := h) h • z by
    obtain ⟨z, hz, heq⟩ := hgen y hy
    rw [deckProjAlg_of_eq ζ hζ (zeta_cube hζ) heig] at heq
    exact ⟨z, hz, heq⟩
  intro x hx
  refine exteriorPower_basis_add_induction D.cubicBasis p
    (fun t => ∃ z : DeRhamAlg K B, z ∈ ⋀[B]^p (KaehlerDifferential K B) ∧
      CubicExt.uElem (h := h) • lieDeriv D.coordU (deckProjAlg ζ hζ ζ t) -
        projKer D.coordU du (deckProjAlg ζ hζ ζ t) =
      CubicExt.ofBase (K := K) (h := h) h • z)
    ⟨0, Submodule.zero_mem _, by simp⟩
    (fun t₁ t₂ ⟨z₁, hz₁, heq₁⟩ ⟨z₂, hz₂, heq₂⟩ =>
      ⟨z₁ + z₂, Submodule.add_mem _ hz₁ hz₂, by
        simp only [map_add, smul_add]
        rw [← heq₁, ← heq₂]; abel⟩)
    (fun b idx => ?_) hx
  let w := ExteriorAlgebra.ιMulti B p (D.cubicBasis ∘ idx)
  have hw_mem : w ∈ ⋀[B]^p (KaehlerDifferential K B) :=
    ExteriorAlgebra.ιMulti_range B p (Set.mem_range_self _)
  have hLw : lieDeriv D.coordU w = 0 := lieDeriv_ιMulti_cubicBasis D idx
  have hL_bw : ∀ c : B, lieDeriv D.coordU (c • w) = D.cubicDeriv c none • w := fun c => by
    rw [Algebra.smul_def, lieDeriv_mul, hLw, mul_zero, add_zero, hL_scalar, ← Algebra.smul_def]
  -- Split into 3 cases on how many indices equal `none` (`du`): 0, 1, or ≥ 2!
  by_cases h0 : ∀ k : Fin p, idx k ≠ none
  · -- Case 0: no `du` factor
    obtain ⟨hσw, hPiw⟩ := deckDeRhamAlg_ιMulti_cubicBasis D ζ hζ idx h0
    have hez := (deckProjAlg_smul_of_fix ζ hζ b hσw).1
    refine ⟨(⟨0, 3 * D.partialH b.p1, 0⟩ : B) • w, Submodule.smul_mem _ _ hw_mem, ?_⟩
    rw [hez, hL_bw, map_smul, hPiw, smul_smul, ← sub_smul, huL_p1 b.p1, mul_smul]
  · push Not at h0
    obtain ⟨k0, hk0⟩ := h0
    by_cases h1 : ∀ k : Fin p, idx k = none → k = k0
    · -- Case 1: unique `du` factor at `k0`
      obtain ⟨hσw, hPiw, _⟩ := deckDeRhamAlg_ιMulti_cubicBasis_one_none D ζ hζ idx k0 hk0 h1
      have hez := (deckProjAlg_smul_of_zeta ζ hζ b hσw).1
      refine ⟨(⟨3 * D.partialH b.p0, 0, 0⟩ : B) • w, Submodule.smul_mem _ _ hw_mem, ?_⟩
      rw [hez, hL_bw, map_smul, hPiw, smul_zero, sub_zero, smul_smul, huL_p0 b.p0, mul_smul]
    · -- Case ≥ 2: two `du` factors → `w = 0`!
      push Not at h1
      obtain ⟨k1, hk1, hne⟩ := h1
      have hw0 : w = 0 :=
        (ExteriorAlgebra.ιMulti B p).map_eq_zero_of_eq (D.cubicBasis ∘ idx)
          (show (D.cubicBasis ∘ idx) k1 = (D.cubicBasis ∘ idx) k0 by simp [hk1, hk0]) hne
      refine ⟨0, Submodule.zero_mem _, by
        change CubicExt.uElem • lieDeriv D.coordU (deckProjAlg ζ hζ ζ (b • w)) -
            projKer D.coordU du (deckProjAlg ζ hζ ζ (b • w)) = _
        simp [hw0]⟩

include D in
/-- **Master Lemma B:** For every `y ∈ ⋀[B]^p Ω¹_{B/K}` in the `ζ`-eigenspace,
`(u² • ι(du)) * y` is divisible by `h` in `⋀[B]^(p+1) Ω¹_{B/K}`! -/
lemma u_sq_du_mul_mem_h (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) {y : DeRhamAlg K (CubicExt h)}
    (hy : y ∈ ⋀[CubicExt h]^p (KaehlerDifferential K (CubicExt h)))
    (heig : deckDeRhamAlg ζ hζ y = ζ • y) :
    ∃ z : DeRhamAlg K (CubicExt h),
      z ∈ ⋀[CubicExt h]^(p + 1) (KaehlerDifferential K (CubicExt h)) ∧
      ((CubicExt.uElem (h := h)) ^ 2 •
        ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)) * y =
      CubicExt.ofBase (K := K) (h := h) h • z := by
  let B := CubicExt h
  let du := KaehlerDifferential.D K B CubicExt.uElem
  have hu2_p1 : ∀ a : A,
      (CubicExt.uElem (h := h)) ^ 2 * (⟨0, a, 0⟩ : B) =
        CubicExt.ofBase (K := K) (h := h) h * ⟨-a, 0, 0⟩ := fun a => by
    apply CubicExt.ext <;>
      simp [CubicExt.uElem, CubicExt.ofBase, pow_two,
        CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2]
  suffices hgen : ∀ x ∈ ⋀[B]^p (KaehlerDifferential K B),
      ∃ z : DeRhamAlg K B, z ∈ ⋀[B]^(p + 1) (KaehlerDifferential K B) ∧
        ((CubicExt.uElem (h := h)) ^ 2 • ExteriorAlgebra.ι B du) * deckProjAlg ζ hζ ζ x =
        CubicExt.ofBase (K := K) (h := h) h • z by
    obtain ⟨z, hz, heq⟩ := hgen y hy
    rw [deckProjAlg_of_eq ζ hζ (zeta_cube hζ) heig] at heq
    exact ⟨z, hz, heq⟩
  intro x hx
  refine exteriorPower_basis_add_induction D.cubicBasis p
    (fun t => ∃ z : DeRhamAlg K B, z ∈ ⋀[B]^(p + 1) (KaehlerDifferential K B) ∧
      ((CubicExt.uElem (h := h)) ^ 2 • ExteriorAlgebra.ι B du) * deckProjAlg ζ hζ ζ t =
      CubicExt.ofBase (K := K) (h := h) h • z)
    ⟨0, Submodule.zero_mem _, by simp⟩
    (fun t₁ t₂ ⟨z₁, hz₁, heq₁⟩ ⟨z₂, hz₂, heq₂⟩ =>
      ⟨z₁ + z₂, Submodule.add_mem _ hz₁ hz₂, by
        simp only [map_add, mul_add, smul_add, heq₁, heq₂]⟩)
    (fun b idx => ?_) hx
  let w := ExteriorAlgebra.ιMulti B p (D.cubicBasis ∘ idx)
  have hw_mem : w ∈ ⋀[B]^p (KaehlerDifferential K B) :=
    ExteriorAlgebra.ιMulti_range B p (Set.mem_range_self _)
  have hduw_mem : ExteriorAlgebra.ι B du * w ∈ ⋀[B]^(p + 1) (KaehlerDifferential K B) := by
    have hdu1 : ExteriorAlgebra.ι B du ∈ ⋀[B]^1 (KaehlerDifferential K B) := by simp
    have hmul := SetLike.GradedMul.mul_mem hdu1 hw_mem
    rwa [show 1 + p = p + 1 by omega] at hmul
  by_cases h0 : ∀ k : Fin p, idx k ≠ none
  · obtain ⟨hσw, _⟩ := deckDeRhamAlg_ιMulti_cubicBasis D ζ hζ idx h0
    have hez := (deckProjAlg_smul_of_fix ζ hζ b hσw).1
    refine ⟨(⟨-b.p1, 0, 0⟩ : B) • (ExteriorAlgebra.ι B du * w), Submodule.smul_mem _ _ hduw_mem, ?_⟩
    rw [hez, smul_mul_assoc, mul_smul_comm, smul_smul, hu2_p1 b.p1, mul_smul]
  · push Not at h0
    obtain ⟨k0, hk0⟩ := h0
    by_cases h1 : ∀ k : Fin p, idx k = none → k = k0
    · obtain ⟨hσw, _, hduw0⟩ := deckDeRhamAlg_ιMulti_cubicBasis_one_none D ζ hζ idx k0 hk0 h1
      have hez := (deckProjAlg_smul_of_zeta ζ hζ b hσw).1
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [hez, smul_mul_assoc, mul_smul_comm, hduw0, smul_zero, smul_zero, smul_zero]
    · push Not at h1
      obtain ⟨k1, hk1, hne⟩ := h1
      have hw0 : w = 0 :=
        (ExteriorAlgebra.ιMulti B p).map_eq_zero_of_eq (D.cubicBasis ∘ idx)
          (show (D.cubicBasis ∘ idx) k1 = (D.cubicBasis ∘ idx) k0 by simp [hk1, hk0]) hne
      refine ⟨0, Submodule.zero_mem _, by
        change (CubicExt.uElem ^ 2 • ExteriorAlgebra.ι B du) * deckProjAlg ζ hζ ζ (b • w) = _
        simp [hw0]⟩

/-- **Master Lemma C (Smooth Local `Tr_π` Isomorphism):**
On any smooth chart `D : SmoothCoordData K A h r`, the pullback `deRhamMap ofBase p` is a
`K`-linear isomorphism `Ω^p_{A/K} ≃ₗ[K] Ω^p_{CubicExt h / K}[1]`! -/
lemma deRhamAlgMap_ofBase_injective (D : SmoothCoordData K A h r) :
    Function.Injective (deRhamAlgMap (CubicExt.ofBase (K := K) (h := h))) := by
  let B := CubicExt h
  let f := CubicExt.ofBase (K := K) (h := h)
  -- For `i : Fin r`, `bB.coord (some i) (kaehlerMap f ω) = f (bA.coord (some i) ω)`!
  have hcoordS : ∀ (i : Fin r) (ω : KaehlerDifferential K A),
      D.cubicBasis.coord (some i) (kaehlerMap f ω) = f (D.basis.coord (some i) ω) := fun i ω => by
    have hrep := (D.basis.sum_repr ω).symm
    rw [hrep, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [kaehlerMap_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul]
    cases idx with
    | none =>
      rw [D.basis_none, kaehlerMap_D, SmoothCoordData.D_ofBase_h (K := K) (h := h), map_smul,
          ← D.cubicBasis_none, Module.Basis.coord_apply, D.cubicBasis.repr_self,
          Finsupp.single_eq_of_ne (by simp), smul_zero, mul_zero,
          ← D.basis_none, Module.Basis.coord_apply, D.basis.repr_self,
          Finsupp.single_eq_of_ne (by simp), map_zero, mul_zero]
    | some j =>
      rw [D.basis_some j, kaehlerMap_D, ← D.cubicBasis_some j,
          Module.Basis.coord_apply, D.cubicBasis.repr_self,
          Module.Basis.coord_apply, ← D.basis_some j, D.basis.repr_self]
      by_cases hji : j = i
      · subst hji; simp [Finsupp.single_eq_same]
      · simp [Finsupp.single_eq_of_ne, Ne.symm hji]
  have hcontrS : ∀ (i : Fin r) (x : DeRhamAlg K A),
      interiorContraction (D.cubicBasis.coord (some i)) (deRhamAlgMap f x) =
        deRhamAlgMap f (interiorContraction (D.basis.coord (some i)) x) := fun i x => by
    induction x using ExteriorAlgebra.induction with
    | algebraMap a =>
      rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap, interiorContraction_algebraMap,
          map_zero]
    | ι ω =>
      rw [deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι,
          deRhamAlgMap_algebraMap, hcoordS i ω]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | mul x y hx hy =>
      rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
          hx, hy, deRhamAlgMap_parity]
  -- Base case `T = {none}`: `x = a₀ + a₁ • dh`, `f(x) = f(a₀) + (-3 u² f(a₁)) • du = 0 → x = 0`!
  let εB : DeRhamAlg K B →ₐ[B] B := ExteriorAlgebra.lift B ⟨0, fun _ => by simp⟩
  have hbase : ∀ x : DeRhamAlg K A,
      projSubset D.basis {none} x = x → deRhamAlgMap f x = 0 → x = 0 := by
    intro x hx hfx
    have hsplit := (projKer_add_wedge_contraction (D.basis.coord none) (D.basis none) x).symm
    have hx0_sub : projSubset D.basis ∅ (projKer (D.basis.coord none) (D.basis none) x) =
        projKer (D.basis.coord none) (D.basis none) x := by
      have h1 : projKer (D.basis.coord none) (D.basis none) x = projSubset D.basis ∅ x := by
        conv_lhs => rw [← hx]
        exact projKer_comp_projSubset_insert D.basis (Finset.notMem_empty none) x
      rw [h1]
      obtain ⟨c, hc⟩ := projSubset_empty D.basis x
      rw [hc, AlgHom.commutes]
    obtain ⟨a0, ha0⟩ := projSubset_empty D.basis (projKer (D.basis.coord none) (D.basis none) x)
    rw [hx0_sub] at ha0
    have hx1_sub : projSubset D.basis ∅ (interiorContraction (D.basis.coord none) x) =
        interiorContraction (D.basis.coord none) x := by
      rw [← hx]
      exact projSubset_interiorContraction_insert D.basis (Finset.notMem_empty none) x
    obtain ⟨a1, ha1⟩ := projSubset_empty D.basis (interiorContraction (D.basis.coord none) x)
    rw [hx1_sub] at ha1
    have hx_form : x = algebraMap A (DeRhamAlg K A) a0 +
        ExteriorAlgebra.ι A (D.basis none) * algebraMap A (DeRhamAlg K A) a1 := by
      rw [hsplit, ha0, ha1]
    rw [hx_form] at hfx ⊢
    -- Apply `interiorContraction D.coordU` to `hfx` to kill `a0` and isolate `-3 u² f(a1) = 0`!
    have hfx_exp : deRhamAlgMap f (algebraMap A (DeRhamAlg K A) a0 +
        ExteriorAlgebra.ι A (D.basis none) * algebraMap A (DeRhamAlg K A) a1) =
        algebraMap B (DeRhamAlg K B) (f a0) +
        algebraMap B (DeRhamAlg K B) (-(3 : B) * CubicExt.uElem ^ 2 * f a1) *
          ExteriorAlgebra.ι B (KaehlerDifferential.D K B CubicExt.uElem) := by
      rw [map_add, map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_algebraMap, deRhamAlgMap_ι,
          D.basis_none, kaehlerMap_D, SmoothCoordData.D_ofBase_h (K := K) (h := h), map_smul,
          Algebra.smul_def, mul_assoc, ← Algebra.commutes (f a1), ← mul_assoc, ← map_mul]
      dsimp only [B]; congr 3; ring
    rw [hfx_exp] at hfx
    have hu := congrArg (interiorContraction D.coordU) hfx
    rw [map_zero, map_add, interiorContraction_algebraMap, zero_add, interiorContraction_mul,
        interiorContraction_algebraMap, zero_mul, zero_add, AlgHom.commutes,
        interiorContraction_ι, D.coordU_du, map_one, mul_one] at hu
    have hεu := congrArg εB hu
    rw [map_zero, AlgHom.commutes] at hεu
    change -(3 : B) * CubicExt.uElem ^ 2 * f a1 = 0 at hεu
    have ha1_zero : a1 = 0 := by
      have hp2 := congrArg CubicExt.p2 hεu
      dsimp only [f, B] at hp2
      have hfp : (CubicExt.ofBase (K := K) (h := h) a1).p0 = a1 ∧
          (CubicExt.ofBase (K := K) (h := h) a1).p1 = 0 ∧
          (CubicExt.ofBase (K := K) (h := h) a1).p2 = 0 := ⟨rfl, rfl, rfl⟩
      simp only [CubicExt.zero_p2, CubicExt.uElem, pow_two,
        CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
        CubicExt.neg_p0, CubicExt.neg_p1, CubicExt.neg_p2,
        CubicExt.ofNat_p0, CubicExt.ofNat_p1, CubicExt.ofNat_p2,
        hfp.1, hfp.2.1, hfp.2.2,
        mul_zero, add_zero, zero_add, sub_zero, neg_zero, mul_one] at hp2
      have h3ne : (3 : K) ≠ 0 := by norm_num
      have h3a : (3 : K) • a1 = 0 := by
        rw [Algebra.smul_def, map_ofNat]
        exact neg_eq_zero.mp (by linear_combination hp2)
      have := congrArg ((3 : K)⁻¹ • ·) h3a
      rwa [smul_smul, inv_mul_cancel₀ h3ne, one_smul, smul_zero] at this
    rw [ha1_zero, map_zero, mul_zero, map_zero, zero_mul, add_zero] at hfx
    rw [ha1_zero, map_zero, mul_zero, add_zero]
    have hε0 := congrArg εB hfx
    rw [map_zero, AlgHom.commutes] at hε0
    change f a0 = 0 at hε0
    have ha0_zero : a0 = 0 := by
      have hp0 := congrArg CubicExt.p0 hε0
      simpa [f] using hp0
    rw [ha0_zero, map_zero]
  -- Induct on `S : Finset (Fin r)` over `insert none (S.image some)`!
  have hkill : ∀ (S : Finset (Fin r)) (x : DeRhamAlg K A),
      projSubset D.basis (insert none (S.image some)) x = x →
      deRhamAlgMap f x = 0 → x = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x hx hfx
      rw [Finset.image_empty] at hx
      exact hbase x hx hfx
    | insert a s ha ih =>
      intro x hx hfx
      have hnotmem : (some a : Option (Fin r)) ∉ insert none (s.image some) := by
        simp [ha]
      have hset : insert none ((insert a s).image some) =
          insert (some a) (insert none (s.image some)) := by
        rw [Finset.image_insert, Finset.insert_comm]
      rw [hset] at hx
      have hsplit := (projKer_add_wedge_contraction (D.basis.coord (some a)) (D.basis (some a)) x).symm
      set x₀ := projKer (D.basis.coord (some a)) (D.basis (some a)) x
      set x₁ := interiorContraction (D.basis.coord (some a)) x
      have hx₁_sub : projSubset D.basis (insert none (s.image some)) x₁ = x₁ := by
        rw [show x₁ = interiorContraction (D.basis.coord (some a))
            (projSubset D.basis (insert (some a) (insert none (s.image some))) x) by rw [hx]]
        exact projSubset_interiorContraction_insert D.basis hnotmem x
      have hfx₁ : deRhamAlgMap f x₁ = 0 := by
        rw [← hcontrS a x, hfx, map_zero]
      have hx₁0 : x₁ = 0 := ih x₁ hx₁_sub hfx₁
      have hx_eq : x = x₀ := by rw [hsplit, hx₁0, mul_zero, add_zero]
      have hx₀_sub : projSubset D.basis (insert none (s.image some)) x₀ = x₀ := by
        have h1 : x₀ = projSubset D.basis (insert none (s.image some)) x := by
          rw [← projKer_comp_projSubset_insert D.basis hnotmem x, hx]
        rw [h1]
        have hidem : ∀ y : DeRhamAlg K A,
            projSubset D.basis (insert none (s.image some))
              (projSubset D.basis (insert none (s.image some)) y) =
            projSubset D.basis (insert none (s.image some)) y := by
          intro y
          induction y using ExteriorAlgebra.induction with
          | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]
          | ι ω =>
            rw [projSubset_ι, projSubset_ι]; congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            congr 1
            rw [map_sum, Finset.sum_eq_single j]
            · have hbj : D.basis.coord j (D.basis j) = 1 := by simp [Module.Basis.coord_apply]
              rw [map_smul, hbj, smul_eq_mul, mul_one]
            · intro i _ hij
              have hbi : D.basis.coord j (D.basis i) = 0 := by
                simp [Module.Basis.coord_apply, Ne.symm hij]
              rw [map_smul, hbi, smul_zero]
            · intro h; exact absurd hj h
          | add u v hu hv => rw [map_add, map_add, hu, hv]
          | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
        exact hidem x
      rw [hx_eq] at hfx ⊢
      exact ih x₀ hx₀_sub hfx
  rw [injective_iff_map_eq_zero]
  intro x hfx
  have huniv : insert (none : Option (Fin r)) ((Finset.univ : Finset (Fin r)).image some) = Finset.univ := by
    ext idx; cases idx <;> simp
  exact hkill Finset.univ x (by rw [huniv]; exact projSubset_univ D.basis x) hfx

end SmoothLocalAnalysis

end SmoothLocalHelperSec

end FptCyclicHomotopy


