-- Prove2me | Definitions.hex_98.hex_91.Def_HeilGiraudinCompositeLattice
-- name    : HeilGiraudinCompositeLattice
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:12:05.890814+00:00
-- url     : https://prove2.me/theorems/9891374d-a1f4-5491-a153-66972c02c519
-- title:
--   Heilbronn Giraudin module GiraudinCompositeLattice
-- statement:
--   Module `GiraudinCompositeLattice` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinCompositeLattice.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_4e.hex_55.Def_HeilGiraudinCompositeSmith

/-! Chinese-remainder row lattice, index, and exponent for the composite Smith data. -/
namespace Heilbronn.Giraudin

noncomputable section

open OAI.Problem355 OrbitSampling Matrix

/-- The row constraints on integer lifts of an integer matrix. -/
abbrev rowLatticeAt (h : ℕ) (A : Matrix (Fin 3) (Fin 3) ℤ) : AddSubgroup (Fin 3 → ℤ) :=
  RowLattice.integerRowLattice h (A.map (Int.castRingHom (ZMod h)))

lemma mem_rowLatticeAt_iff (h : ℕ) (A : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) :
    v ∈ rowLatticeAt h A ↔
      ∃ w : Fin 3 → ZMod h, w ᵥ* A.map (Int.castRingHom (ZMod h)) = RowLattice.reduction h v :=
  Iff.rfl

lemma crt_left_map_vecMul {m n : ℕ} (hc : m.Coprime n) (A : Matrix (Fin 3) (Fin 3) ℤ)
    (w : Fin 3 → ZMod (m * n)) (j : Fin 3) :
    crtLeft hc ((w ᵥ* A.map (Int.castRingHom (ZMod (m * n)))) j) =
      (((crtLeft hc) ∘ w) ᵥ* A.map (Int.castRingHom (ZMod m))) j := by
  simp [vecMul, dotProduct]

lemma crt_right_map_vecMul {m n : ℕ} (hc : m.Coprime n) (A : Matrix (Fin 3) (Fin 3) ℤ)
    (w : Fin 3 → ZMod (m * n)) (j : Fin 3) :
    crtRight hc ((w ᵥ* A.map (Int.castRingHom (ZMod (m * n)))) j) =
      (((crtRight hc) ∘ w) ᵥ* A.map (Int.castRingHom (ZMod n))) j := by
  simp [vecMul, dotProduct]

/-- The preimage of the row span is the intersection of the two prime-part lattices. -/
theorem rowLatticeAt_crt {m n : ℕ} (hc : m.Coprime n) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    rowLatticeAt (m * n) A = rowLatticeAt m A ⊓ rowLatticeAt n A := by
  ext v
  change v ∈ rowLatticeAt (m * n) A ↔ v ∈ rowLatticeAt m A ∧ v ∈ rowLatticeAt n A
  simp only [mem_rowLatticeAt_iff]
  constructor
  · rintro ⟨w, hw⟩
    constructor
    · refine ⟨crtLeft hc ∘ w, funext fun j => ?_⟩
      rw [← crt_left_map_vecMul, hw]
      exact map_intCast (crtLeft hc) _
    · refine ⟨crtRight hc ∘ w, funext fun j => ?_⟩
      rw [← crt_right_map_vecMul, hw]
      exact map_intCast (crtRight hc) _
  · rintro ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩
    let w : Fin 3 → ZMod (m * n) := fun j => (ZMod.chineseRemainder hc).symm (w₁ j, w₂ j)
    have hw₁ : crtLeft hc ∘ w = w₁ := funext fun j =>
      congrArg Prod.fst ((ZMod.chineseRemainder hc).apply_symm_apply (w₁ j, w₂ j))
    have hw₂ : crtRight hc ∘ w = w₂ := funext fun j =>
      congrArg Prod.snd ((ZMod.chineseRemainder hc).apply_symm_apply (w₁ j, w₂ j))
    refine ⟨w, funext fun j => crt_joint_injective hc ?_ ?_⟩
    · rw [crt_left_map_vecMul, hw₁, h₁]
      exact (map_intCast (crtLeft hc) _).symm
    · rw [crt_right_map_vecMul, hw₂, h₂]
      exact (map_intCast (crtRight hc) _).symm

lemma index_inf_eq_mul_of_coprime {G : Type*} [AddGroup G] (L M : AddSubgroup G)
    (hL : L.index ≠ 0) (hM : M.index ≠ 0) (hc : L.index.Coprime M.index) :
    (L ⊓ M).index = L.index * M.index := by
  apply Nat.le_antisymm AddSubgroup.index_inf_le
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (AddSubgroup.index_inf_ne_zero hL hM))
    (hc.mul_dvd_of_dvd_of_dvd (AddSubgroup.index_dvd_of_le inf_le_left)
      (AddSubgroup.index_dvd_of_le inf_le_right))

lemma rowLatticeAt_index_congr (A : Matrix (Fin 3) (Fin 3) ℤ) {m n : ℕ} (h : m = n) :
    rowLatticeAt m A = rowLatticeAt n A := congrArg (fun d => rowLatticeAt d A) h

/-- The composite lattice has index `D E`. -/
theorem giraudin_rowLattice_index {r B₂ : ℕ} (hr : r.Prime) (hB : B₂.Prime) (hrB : r ≠ B₂)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (a : PrimePowerData r 1260 (Matrix.transpose (matrixColumnResidues (r ^ 1260) A)))
    (b : PrimePowerData B₂ 1259 (Matrix.transpose (matrixColumnResidues (B₂ ^ 1259) A))) :
    (rowLatticeAt (giraudinMainModulus r B₂) A).index =
      (r ^ a.b * B₂ ^ b.b) * (r ^ a.e * B₂ ^ b.e) := by
  have h₁ : (rowLatticeAt (r ^ 1260) A).index = r ^ a.b * r ^ a.e :=
    a.row_lattice_index hr.ne_zero
  have h₂ : (rowLatticeAt (B₂ ^ 1259) A).index = B₂ ^ b.b * B₂ ^ b.e :=
    b.row_lattice_index hB.ne_zero
  rw [rowLatticeAt_index_congr A (giraudin_main_modulus_factor r B₂),
    rowLatticeAt_crt (Nat.coprime_pow_primes 1260 1259 hr hB hrB), index_inf_eq_mul_of_coprime]
  · rw [h₁, h₂]
    ac_rfl
  · rw [h₁]
    exact mul_ne_zero (pow_ne_zero _ hr.ne_zero) (pow_ne_zero _ hr.ne_zero)
  · rw [h₂]
    exact mul_ne_zero (pow_ne_zero _ hB.ne_zero) (pow_ne_zero _ hB.ne_zero)
  · rw [h₁, h₂, ← pow_add, ← pow_add]
    exact Nat.coprime_pow_primes _ _ hr hB hrB

/-- Every multiple by `E` lies in the composite row lattice. -/
theorem giraudin_rowLattice_multiple {r B₂ : ℕ} (hr : r.Prime) (hB : B₂.Prime) (hrB : r ≠ B₂)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (a : PrimePowerData r 1260 (Matrix.transpose (matrixColumnResidues (r ^ 1260) A)))
    (b : PrimePowerData B₂ 1259 (Matrix.transpose (matrixColumnResidues (B₂ ^ 1259) A)))
    (v : Fin 3 → ℤ) :
    (r ^ a.e * B₂ ^ b.e) • v ∈ rowLatticeAt (giraudinMainModulus r B₂) A := by
  rw [rowLatticeAt_index_congr A (giraudin_main_modulus_factor r B₂),
    rowLatticeAt_crt (Nat.coprime_pow_primes 1260 1259 hr hB hrB)]
  constructor
  · rw [mul_comm, mul_smul]
    exact AddSubgroup.nsmul_mem _ (a.multiple_mem_row_lattice v) _
  · rw [mul_smul]
    exact AddSubgroup.nsmul_mem _ (b.multiple_mem_row_lattice v) _

/-- All rows of an integral orbit lift are in the integer row lattice. -/
theorem giraudin_lift_rows_mem {r M B₂ q L : ℕ} [Fact r.Prime]
    [NeZero (giraudinMainModulus r B₂)] {shift : Fin 3 → ℤ}
    {x : Fin 3 → GaloisField r 3} {u : Fin 3 → Fin 1260 → Fin M}
    {a : Fin 3 → IntegerSampling.Box (L * (giraudinMainModulus r B₂ * q)) 3 shift}
    (ha : (fun i => IntegerSampling.residue (giraudinMainModulus r B₂) (a i)) ∈
        orbitFinset (MainGroup (giraudinMainModulus r B₂)) (giraudinSampleResidues B₂ x u))
    (i : Fin 3) : (integralMatrix a) i ∈ rowLatticeAt (giraudinMainModulus r B₂)
      (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) := by
  apply OrbitRowLattice.row_mem_integerRowLattice_of_reduction_mem_slOrbit
  obtain ⟨G, hG⟩ := integralMatrix_reduction_of_mem_orbit _ _ _ _ _ _ ha
  exact ⟨G, hG.symm⟩

end
end Heilbronn.Giraudin

#print axioms Heilbronn.Giraudin.giraudin_rowLattice_index
#print axioms Heilbronn.Giraudin.giraudin_rowLattice_multiple
#print axioms Heilbronn.Giraudin.giraudin_lift_rows_mem


