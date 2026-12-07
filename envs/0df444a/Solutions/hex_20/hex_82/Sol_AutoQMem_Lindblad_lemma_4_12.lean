-- Prove2me | solution 1 for AutoQMem.Lindblad.lemma_4_12
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:28:18.401844+00:00
-- url     : https://prove2.me/submissions/27cc0f75-6ec9-45cb-950d-a9feceed479f

import Mathlib
import Definitions.hex_43.hex_fa.Def_AutoQMem_Lindblad_LogicalQubit_PhiX__43fab1
import Definitions.hex_35.hex_6a.Def_AutoQMem_Lindblad_LogicalQubit_inVX
import Definitions.hex_29.hex_87.Def_AutoQMem_Lindblad_pauliAt
open Matrix

namespace AutoQMem.Lindblad.L412

open AutoQMem.Lindblad

variable {n : ℕ}

lemma neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [ZMod.val_add, ← pow_add, ← neg_one_pow_eq_pow_mod_two]

lemma neg_one_pow_val_mul_self (a : ZMod 2) : (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ a.val = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

lemma pauliZ_mul_pauliX (u v : Fin n → ZMod 2) :
    pauliZ u * pauliX v = (-1 : ℂ) ^ (u ⬝ᵥ v).val • (pauliX v * pauliZ u) := by
  ext x y
  simp only [pauliZ, pauliX, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [dotProduct_add, neg_one_pow_val_add]; ring
  · simp

lemma pauliX_mul_pauliZ (u v : Fin n → ZMod 2) :
    pauliX v * pauliZ u = (-1 : ℂ) ^ (u ⬝ᵥ v).val • (pauliZ u * pauliX v) := by
  rw [pauliZ_mul_pauliX, smul_smul, neg_one_pow_val_mul_self, one_smul]

lemma pauliX_mul (u v : Fin n → ZMod 2) : pauliX u * pauliX v = pauliX (u + v) := by
  ext x y
  simp only [pauliX, mul_apply, of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (y + v)]
  simp only [Finset.mem_univ, if_true]
  congr 1
  apply propext
  rw [add_assoc, add_comm v u]

lemma pauliZ_mul (u v : Fin n → ZMod 2) : pauliZ u * pauliZ v = pauliZ (u + v) := by
  simp only [pauliZ, diagonal_mul_diagonal]
  congr 1; funext x
  rw [add_dotProduct, neg_one_pow_val_add]

lemma add_self' (u : Fin n → ZMod 2) : u + u = 0 := by
  funext j; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero _

lemma pauliX_zero : pauliX (0 : Fin n → ZMod 2) = 1 := by
  ext x y; simp [pauliX, one_apply]

lemma pauliZ_zero : pauliZ (0 : Fin n → ZMod 2) = 1 := by
  simp [pauliZ]

lemma pauliX_mul_self (u : Fin n → ZMod 2) : pauliX u * pauliX u = 1 := by
  rw [pauliX_mul, add_self', pauliX_zero]

lemma pauliZ_mul_self (u : Fin n → ZMod 2) : pauliZ u * pauliZ u = 1 := by
  rw [pauliZ_mul, add_self', pauliZ_zero]

/-- Conjugation by an involution, as an algebra endomorphism. -/
noncomputable def conjHom (P : Op n) (hP : P * P = 1) : Op n →ₐ[ℂ] Op n where
  toFun M := P * M * P
  map_one' := by simp [hP]
  map_mul' M N := by
    calc P * (M * N) * P = P * M * (P * P) * N * P := by rw [hP]; simp [mul_assoc]
      _ = P * M * P * (P * N * P) := by simp [mul_assoc]
  map_zero' := by simp
  map_add' M N := by simp [mul_add, add_mul]
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, hP]

lemma conjHom_apply (P : Op n) (hP : P * P = 1) (M : Op n) : conjHom P hP M = P * M * P := rfl

lemma conj_mem_adjoin {ι : Type*} (g : ι → Op n) (P : Op n) (hP : P * P = 1)
    (t : ι → ZMod 2) (hg : ∀ a, P * g a * P = (-1 : ℂ) ^ (t a).val • g a) {A : Op n}
    (hA : A ∈ Algebra.adjoin ℂ (Set.range g)) :
    P * A * P ∈ Algebra.adjoin ℂ (Set.range g) := by
  have hle : Algebra.adjoin ℂ (Set.range g) ≤
      (Algebra.adjoin ℂ (Set.range g)).comap (conjHom P hP) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    show conjHom P hP (g a) ∈ Algebra.adjoin ℂ (Set.range g)
    rw [conjHom_apply, hg a]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self a)) _
  exact hle hA

/-- The syndrome projector built from generators `g`. -/
noncomputable def gproj {m : ℕ} (g : Fin m → Op n) (s : Fin m → ZMod 2) : Op n :=
  (List.ofFn fun a => (1 / 2 : ℂ) • (1 + (-1 : ℂ) ^ (s a).val • g a)).prod

lemma conj_gproj {m : ℕ} (g : Fin m → Op n) (P : Op n) (hP : P * P = 1)
    (t : Fin m → ZMod 2) (hg : ∀ a, P * g a * P = (-1 : ℂ) ^ (t a).val • g a)
    (s : Fin m → ZMod 2) : P * gproj g s * P = gproj g (s + t) := by
  rw [← conjHom_apply P hP, gproj, map_list_prod, List.map_ofFn, gproj]
  congr 1
  apply List.ofFn_inj.2
  funext a
  simp only [Function.comp, map_smul, map_add, map_one, conjHom_apply, hg a, smul_smul,
    Pi.add_apply, neg_one_pow_val_add]

lemma phi_shift {m : ℕ} (g : Fin m → Op n) (P L : Op n) (hP : P * P = 1)
    (t : Fin m → ZMod 2) (hg : ∀ a, P * g a * P = (-1 : ℂ) ^ (t a).val • g a) (c : ZMod 2)
    (hLP : L * P = (-1 : ℂ) ^ c.val • (P * L)) (O : Op n) (s : Fin m → ZMod 2) :
    (L * (P * O * P) * gproj g s).trace / (gproj g s).trace =
      (-1 : ℂ) ^ c.val * ((L * O * gproj g (s + t)).trace / (gproj g (s + t)).trace) := by
  have hden : (gproj g (s + t)).trace = (gproj g s).trace := by
    rw [← conj_gproj g P hP t hg s, mul_assoc, trace_mul_comm, mul_assoc, hP, mul_one]
  have hnum : (L * (P * O * P) * gproj g s).trace =
      (-1 : ℂ) ^ c.val * (L * O * gproj g (s + t)).trace := by
    rw [← conj_gproj g P hP t hg s]
    have : L * (P * O * P) * gproj g s = (-1 : ℂ) ^ c.val • (P * (L * O * P * gproj g s)) := by
      rw [← mul_assoc L, ← mul_assoc L, hLP]; simp [mul_assoc]
    rw [this, trace_smul, trace_mul_comm, smul_eq_mul]
    congr 1
    simp [mul_assoc]
  rw [hnum, hden, mul_div_assoc]

end AutoQMem.Lindblad.L412

open AutoQMem.Lindblad AutoQMem.Lindblad.L412 in
theorem solution {n' mX mZ : ℕ} (C : CSSCode (n' + 1) mX mZ) (Q : LogicalQubit C) (i : Fin (n' + 1)) :
    (∀ O : Op (n' + 1), Q.inVX O →
      Q.inVX (pauliAt .Z i * O * pauliAt .Z i) ∧
        ∀ e, Q.PhiX (pauliAt .Z i * O * pauliAt .Z i) e = Q.PhiX O (e + Pi.single i 1)) ∧
    (∀ O : Op (n' + 1), Q.inVZ O →
      Q.inVZ (pauliAt .X i * O * pauliAt .X i) ∧
        ∀ e, Q.PhiZ (pauliAt .X i * O * pauliAt .X i) e = Q.PhiZ O (e + Pi.single i 1)) := by
  have hgX : ∀ a, pauliZ (Pi.single i 1) * C.stabX a * pauliZ (Pi.single i 1) =
      (-1 : ℂ) ^ (C.HX a i).val • C.stabX a := fun a => by
    show pauliZ _ * pauliX (C.HX a) * pauliZ _ = _
    rw [pauliZ_mul_pauliX, smul_mul_assoc, mul_assoc, pauliZ_mul_self, mul_one,
      single_one_dotProduct]
    rfl
  have hgZ : ∀ b, pauliX (Pi.single i 1) * C.stabZ b * pauliX (Pi.single i 1) =
      (-1 : ℂ) ^ (C.HZ b i).val • C.stabZ b := fun b => by
    show pauliX _ * pauliZ (C.HZ b) * pauliX _ = _
    rw [pauliX_mul_pauliZ, smul_mul_assoc, mul_assoc, pauliX_mul_self, mul_one,
      dotProduct_single_one]
    rfl
  have hLX : pauliX Q.lX * pauliZ (Pi.single i 1) =
      (-1 : ℂ) ^ (Q.lX i).val • (pauliZ (Pi.single i 1) * pauliX Q.lX) := by
    rw [pauliX_mul_pauliZ, single_one_dotProduct]
  have hLZ : pauliZ Q.lZ * pauliX (Pi.single i 1) =
      (-1 : ℂ) ^ (Q.lZ i).val • (pauliX (Pi.single i 1) * pauliZ Q.lZ) := by
    rw [pauliZ_mul_pauliX, dotProduct_single_one]
  simp only [pauliAt]
  refine ⟨fun O hO => ⟨?_, fun e => ?_⟩, fun O hO => ⟨?_, fun e => ?_⟩⟩
  · obtain ⟨A, hA, rfl⟩ := hO
    refine ⟨(-1 : ℂ) ^ (Q.lX i).val •
        (pauliZ (Pi.single i 1) * A * pauliZ (Pi.single i 1)),
      Subalgebra.smul_mem _
        (conj_mem_adjoin C.stabX _ (pauliZ_mul_self _) (fun a => C.HX a i) hgX hA) _, ?_⟩
    rw [← mul_assoc (pauliZ _), pauliZ_mul_pauliX, single_one_dotProduct,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
    simp only [mul_assoc]
  · simp only [LogicalQubit.PhiX, CSSCode.eigX]
    change (-1 : ℂ) ^ _ * ((pauliX Q.lX * _ * gproj C.stabX _).trace /
        (gproj C.stabX _).trace) =
      (-1 : ℂ) ^ _ * ((pauliX Q.lX * O * gproj C.stabX _).trace / (gproj C.stabX _).trace)
    rw [phi_shift C.stabX (pauliZ (Pi.single i 1)) (pauliX Q.lX) (pauliZ_mul_self _)
      (fun a => C.HX a i) hgX (Q.lX i) hLX]
    rw [mulVec_add, mulVec_single_one, dotProduct_add, dotProduct_single_one,
      neg_one_pow_val_add]
    ring_nf
    rfl
  · obtain ⟨B, hB, rfl⟩ := hO
    refine ⟨(-1 : ℂ) ^ (Q.lZ i).val •
        (pauliX (Pi.single i 1) * B * pauliX (Pi.single i 1)),
      Subalgebra.smul_mem _
        (conj_mem_adjoin C.stabZ _ (pauliX_mul_self _) (fun b => C.HZ b i) hgZ hB) _, ?_⟩
    rw [← mul_assoc (pauliX _), pauliX_mul_pauliZ, dotProduct_single_one,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
    simp only [mul_assoc]
  · simp only [LogicalQubit.PhiZ, CSSCode.eigZ]
    change (-1 : ℂ) ^ _ * ((pauliZ Q.lZ * _ * gproj C.stabZ _).trace /
        (gproj C.stabZ _).trace) =
      (-1 : ℂ) ^ _ * ((pauliZ Q.lZ * O * gproj C.stabZ _).trace / (gproj C.stabZ _).trace)
    rw [phi_shift C.stabZ (pauliX (Pi.single i 1)) (pauliZ Q.lZ) (pauliX_mul_self _)
      (fun b => C.HZ b i) hgZ (Q.lZ i) hLZ]
    rw [mulVec_add, mulVec_single_one, dotProduct_add, dotProduct_single_one,
      neg_one_pow_val_add]
    ring_nf
    rfl
