-- Prove2me | solution 1 for AdvFaultPCP.claim_4_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:34:29.243011+00:00
-- url     : https://prove2.me/submissions/470b8e23-98eb-401e-bda3-67df3a5d821f

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes

set_option autoImplicit false

open AdvFaultPCP

namespace P2M_3d69e93a

/-- A linear map applied to a vector, expanded in the standard basis (for any decidable-equality
instance used to build the basis vectors). -/
lemma sum_mul_single {κ N F : Type*} [Fintype κ] [Field F] {d : DecidableEq κ}
    (f : (κ → F) →ₗ[F] (N → F)) (y : κ → F) (t : N) :
    ∑ a, y a * f (@Pi.single κ (fun _ => F) _ d a 1) t = f y t := by
  have hy : y = ∑ a, y a • (@Pi.single κ (fun _ => F) _ d a 1) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]

/-- Multiplicativity of the tensor encoding on pure tensors, in expanded form. -/
lemma sum_prod_mul_prod_single {ι κ N F : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Field F]
    {d : DecidableEq κ} (f : (κ → F) →ₗ[F] (N → F)) (y : ι → κ → F) (j : ι → N) :
    ∑ m : ι → κ, (∏ i, y i (m i)) * ∏ i, f (@Pi.single κ (fun _ => F) _ d (m i) 1) (j i) =
      ∏ i, f (y i) (j i) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => y i a * f (@Pi.single κ (fun _ => F) _ d a 1) (j i))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact sum_mul_single f (y i) (j i)

/-- The coefficient extraction on the systematic part. -/
lemma sum_sum_prod_single {ι κ F : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Field F]
    {d : DecidableEq κ} (x1 x2 : (ι → κ) → F) (m' : ι → κ) :
    ∑ m1 : ι → κ, ∑ m2 : ι → κ, x1 m1 * x2 m2 *
      ∏ i, (@Pi.single κ (fun _ => F) _ d (m1 i) 1 (m' i) *
        @Pi.single κ (fun _ => F) _ d (m2 i) 1 (m' i)) =
    x1 m' * x2 m' := by
  have hprod : ∀ m1 : ι → κ, ∏ i, @Pi.single κ (fun _ => F) _ d (m1 i) 1 (m' i) =
      if m1 = m' then 1 else 0 := by
    intro m1
    split_ifs with h
    · subst h; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi])
  have hterm : ∀ m1 m2 : ι → κ, x1 m1 * x2 m2 *
      ((if m1 = m' then (1 : F) else 0) * (if m2 = m' then (1 : F) else 0)) =
      (if m1 = m' then x1 m1 else 0) * (if m2 = m' then x2 m2 else 0) := by
    intro m1 m2
    split_ifs <;> ring
  simp_rw [Finset.prod_mul_distrib, hprod, hterm, ← Finset.sum_mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

section
open Classical

/-- The abstract computation: the Schur product of two tensor encodings is a tensor encoding
under the encoding map of the Schur-square code. -/
theorem schur_tensorEnc {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] {κ κ' N : Type*}
    [Fintype κ] [Fintype κ']
    (enc : (κ → F) → (N → F))
    (enc' : (κ' → F) → (N → F)) (E' : (κ' → F) →ₗ[F] (N → F)) (hE' : ∀ x, E' x = enc' x)
    (Y : (κ → F) → (κ → F) → (κ' → F))
    (hY : ∀ v w, enc' (Y v w) = enc v * enc w) (x1 x2 : (ι → κ) → F) :
    ∃ z : (ι → κ') → F,
      tensorEncGen (fun _ => κ) (fun _ => N) (fun _ => enc) x1 *
        tensorEncGen (fun _ => κ) (fun _ => N) (fun _ => enc) x2 =
      tensorEncGen (fun _ => κ') (fun _ => N) (fun _ => enc') z ∧
      ∀ m, z m = ∑ m1 : ι → κ, ∑ m2 : ι → κ, x1 m1 * x2 m2 *
        ∏ i, Y (Pi.single (m1 i) 1) (Pi.single (m2 i) 1) (m i) := by
  refine ⟨fun m => ∑ m1 : ι → κ, ∑ m2 : ι → κ, x1 m1 * x2 m2 *
        ∏ i, Y (Pi.single (m1 i) 1) (Pi.single (m2 i) 1) (m i), ?_, fun m => rfl⟩
  funext j
  simp only [tensorEncGen, Pi.mul_apply]
  have key : ∀ m1 m2 : ι → κ, ∑ m : ι → κ',
      (∏ i, Y (Pi.single (m1 i) 1) (Pi.single (m2 i) 1) (m i)) *
        ∏ i, enc' (Pi.single (m i) 1) (j i) =
      (∏ i, enc (Pi.single (m1 i) 1) (j i)) * ∏ i, enc (Pi.single (m2 i) 1) (j i) := by
    intro m1 m2
    simp_rw [← hE']
    rw [sum_prod_mul_prod_single E' (fun i => Y (Pi.single (m1 i) 1) (Pi.single (m2 i) 1)) j]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hE', hY]
    rfl
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m1 _ => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m2 _ => ?_)
  rw [mul_mul_mul_comm, ← key m1 m2, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => by ring)

end

end P2M_3d69e93a

open P2M_3d69e93a

theorem solution {F : Type} [Field F] [Fintype F] (n : ℕ) (C0 : Submodule F (Fin n → F))
    (K0' K0'' : Finset (Fin n)) (hdisj : Disjoint K0' K0'')
    (Enc0 : (↥K0' → F) ≃ₗ[F] C0) (hsys : IsSystematicOn (fun x => (Enc0 x : Fin n → F)) Subtype.val)
    (Enc0' : (↥(K0' ∪ K0'') → F) ≃ₗ[F] schurSpan C0 C0)
    (hsys' : IsSystematicOn (fun x => (Enc0' x : Fin n → F)) Subtype.val)
    (u : ℕ) (I : Finset (Fin u)) (x1 x2 : (↥I → ↥K0') → F) :
    ∃ x' : {m : ↥I → ↥(K0' ∪ K0'') // ¬ ∀ i, (m i : Fin n) ∈ K0'} → F,
      tensorEncGen (fun _ : ↥I => ↥K0') (fun _ => Fin n) (fun _ x => (Enc0 x : Fin n → F)) x1 *
        tensorEncGen (fun _ : ↥I => ↥K0') (fun _ => Fin n) (fun _ x => (Enc0 x : Fin n → F)) x2 =
      tensorEncGen (fun _ : ↥I => ↥(K0' ∪ K0'')) (fun _ => Fin n)
        (fun _ x => (Enc0' x : Fin n → F))
        (fun m => if h : ∀ i, (m i : Fin n) ∈ K0' then (x1 * x2) (fun i => ⟨m i, h i⟩)
          else x' ⟨m, h⟩) := by
  have hmem : ∀ v w : ↥K0' → F,
      ((Enc0 v : Fin n → F) * (Enc0 w : Fin n → F)) ∈ schurSpan C0 C0 :=
    fun v w => Submodule.subset_span ⟨_, (Enc0 v).2, _, (Enc0 w).2, rfl⟩
  let Y : (↥K0' → F) → (↥K0' → F) → (↥(K0' ∪ K0'') → F) :=
    fun v w => Enc0'.symm ⟨_, hmem v w⟩
  have hY : ∀ v w, (Enc0' (Y v w) : Fin n → F) = (Enc0 v : Fin n → F) * (Enc0 w : Fin n → F) := by
    intro v w
    simp [Y]
  obtain ⟨z, hz, hzdef⟩ := schur_tensorEnc (ι := ↥I) (fun x => (Enc0 x : Fin n → F))
    (fun x => (Enc0' x : Fin n → F)) ((schurSpan C0 C0).subtype ∘ₗ Enc0'.toLinearMap)
    (fun x => rfl) Y hY x1 x2
  refine ⟨fun p => z p.1, ?_⟩
  rw [hz]
  congr 1
  funext m
  split_ifs with h
  · rw [hzdef, Pi.mul_apply]
    have hYK : ∀ (v w : ↥K0' → F) (i : ↥I), Y v w (m i) = v ⟨m i, h i⟩ * w ⟨m i, h i⟩ := by
      intro v w i
      have h1 := hsys' (Y v w) (m i)
      have h2 := hsys v ⟨m i, h i⟩
      have h3 := hsys w ⟨m i, h i⟩
      simp only at h1 h2 h3
      rw [← h1, hY, Pi.mul_apply, ← h2, ← h3]
    simp only [hYK]
    exact sum_sum_prod_single x1 x2 (fun i => ⟨m i, h i⟩)
  · rfl
