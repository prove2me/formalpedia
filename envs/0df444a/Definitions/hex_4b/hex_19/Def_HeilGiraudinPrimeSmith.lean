-- Prove2me | Definitions.hex_4b.hex_19.Def_HeilGiraudinPrimeSmith
-- name    : HeilGiraudinPrimeSmith
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:07:57.094915+00:00
-- url     : https://prove2.me/theorems/4b192943-609e-53fa-b69f-38a91886dfe1
-- title:
--   Heilbronn Giraudin module GiraudinPrimeSmith
-- statement:
--   Module `GiraudinPrimeSmith` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinPrimeSmith.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

/- Copyright OpenAI. Licensed under the Apache License, Version 2.0. -/
import Definitions.hex_c8.hex_ee.Def_HeilGiraudinPrimeOrbit

/-! Port of the prime-power Smith and row-lattice lemmas from the local OpenAI reference. -/

/-! `OAI.Geometry.HeilbronnTriangle.DiagonalStabilizer`. -/

namespace OAI


noncomputable section

namespace Problem355.DiagonalStabilizer

open Matrix

variable {R : Type*} [CommRing R]

def diagonal3 (D E : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![1, D, E]

abbrev Ann (a : R) := {x : R // x * a = 0}

abbrev FixingMatrices (D E : R) :=
  {A : Matrix (Fin 3) (Fin 3) R // A * diagonal3 D E = diagonal3 D E}

lemma fixing_entry {D E : R} (A : FixingMatrices D E) (i j : Fin 3) :
    A.val i j * ![1, D, E] j = if i = j then ![1, D, E] j else 0 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M i j) A.property
  by_cases hij : i = j
  · simpa [diagonal3, Matrix.mul_diagonal, Matrix.diagonal_apply, hij] using h
  · simpa [diagonal3, Matrix.mul_diagonal, Matrix.diagonal_apply, hij] using h

lemma fixing_first_column {D E : R} (A : FixingMatrices D E) (i : Fin 3) :
    A.val i 0 = if i = 0 then 1 else 0 := by
  simpa using fixing_entry A i 0

lemma fixing_other_column {D E : R} (A : FixingMatrices D E) (i j : Fin 3) :
    (A.val i j - if i = j then 1 else 0) * ![1, D, E] j = 0 := by
  have h := fixing_entry A i j
  by_cases hij : i = j
  · simpa [hij, sub_mul] using sub_eq_zero.mpr h
  · simpa [hij] using h

def encode {D E : R} (A : FixingMatrices D E) :
    (Fin 3 → Ann D) × (Fin 3 → Ann E) :=
  (fun i => ⟨A.val i 1 - if i = 1 then 1 else 0,
      by simpa using fixing_other_column A i 1⟩,
   fun i => ⟨A.val i 2 - if i = 2 then 1 else 0,
      by simpa using fixing_other_column A i 2⟩)

lemma encode_injective {D E : R} : Function.Injective (encode (D := D) (E := E)) := by
  intro A A' h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases j
  · change A.val i 0 = A'.val i 0
    exact (fixing_first_column A i).trans (fixing_first_column A' i).symm
  · change A.val i 1 = A'.val i 1
    have hv := congrArg (fun z => ((Prod.fst z) i).val) h
    simpa only [encode, sub_left_inj] using hv
  · change A.val i 2 = A'.val i 2
    have hv := congrArg (fun z => ((Prod.snd z) i).val) h
    simpa only [encode, sub_left_inj] using hv

theorem card_fixingMatrices_le [Finite R] (D E : R) :
    Nat.card (FixingMatrices D E) ≤ Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin] using
    Nat.card_le_card_of_injective (encode (D := D) (E := E)) encode_injective

abbrev FixingUnits (C : Matrix (Fin 3) (Fin 3) R) :=
  {A : Matrix.GeneralLinearGroup (Fin 3) R // (A.val : Matrix (Fin 3) (Fin 3) R) * C = C}

def forgetUnits {D E : R} (A : FixingUnits (diagonal3 D E)) : FixingMatrices D E :=
  ⟨A.val.val, A.property⟩

lemma forgetUnits_injective {D E : R} :
    Function.Injective (forgetUnits (D := D) (E := E)) := by
  intro A A' h
  apply Subtype.ext
  apply Units.ext
  exact congrArg Subtype.val h

theorem card_fixingUnits_diagonal_le [Finite R] (D E : R) :
    Nat.card (FixingUnits (diagonal3 D E)) ≤
      Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  exact (Nat.card_le_card_of_injective forgetUnits forgetUnits_injective).trans
    (card_fixingMatrices_le D E)

def conjugateFixing {C D : Matrix (Fin 3) (Fin 3) R}
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * D * (Q : Matrix (Fin 3) (Fin 3) R))
    (A : FixingUnits C) : FixingUnits D := by
  refine ⟨P⁻¹ * A.val * P, ?_⟩
  have h := A.property
  simp only [hC] at h
  have h' : (A.val.val * P.val * D) * Q.val = (P.val * D) * Q.val := by
    simpa only [Matrix.mul_assoc] using h
  have h'' : A.val.val * P.val * D = P.val * D := Q.isUnit.mul_right_cancel h'
  apply P.isUnit.mul_left_cancel
  simpa only [Units.val_mul, ← Matrix.mul_assoc, Units.mul_inv, one_mul] using h''

lemma conjugateFixing_injective {C D : Matrix (Fin 3) (Fin 3) R}
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * D * (Q : Matrix (Fin 3) (Fin 3) R)) :
    Function.Injective (conjugateFixing P Q hC) := by
  intro A A' h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  change P⁻¹ * A.val * P = P⁻¹ * A'.val * P at h'
  exact mul_left_cancel (mul_right_cancel h')

theorem card_fixingUnits_of_diagonal_form_le [Finite R]
    (C : Matrix (Fin 3) (Fin 3) R) (D E : R)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonal3 D E *
      (Q : Matrix (Fin 3) (Fin 3) R)) :
    Nat.card (FixingUnits C) ≤ Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  exact (Nat.card_le_card_of_injective (conjugateFixing P Q hC)
    (conjugateFixing_injective P Q hC)).trans (card_fixingUnits_diagonal_le D E)

theorem card_stabilizer_of_diagonal_form_le [Finite R]
    (C : Matrix (Fin 3) (Fin 3) R) (D E : R)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonal3 D E *
      (Q : Matrix (Fin 3) (Fin 3) R)) :
    Nat.card (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 3) R) C) ≤
      Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  change Nat.card (FixingUnits C) ≤ _
  exact card_fixingUnits_of_diagonal_form_le C D E P Q hC

end Problem355.DiagonalStabilizer

end

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.RowLattice`. -/

namespace OAI


noncomputable section

namespace Problem355.RowLattice

open Matrix DiagonalStabilizer

variable {R : Type*} [CommRing R]

abbrev RowKernel (C : Matrix (Fin 3) (Fin 3) R) :=
  {v : Fin 3 → R // v ᵥ* C = 0}

def rowImage (C : Matrix (Fin 3) (Fin 3) R) : AddSubgroup (Fin 3 → R) :=
  C.vecMulLinear.toAddMonoidHom.range

lemma rowImage_index_eq_card_kernel [Finite R] (C : Matrix (Fin 3) (Fin 3) R) :
    (rowImage C).index = Nat.card (RowKernel C) := by
  exact AddSubgroup.index_range

def diagonalKernelEquiv (D E : R) :
    RowKernel (diagonal3 D E) ≃ Ann D × Ann E where
  toFun v :=
    (⟨v.val 1, by
      have h := congrFun v.property 1
      simpa [diagonal3, Matrix.vecMul_diagonal] using h⟩,
     ⟨v.val 2, by
      have h := congrFun v.property 2
      simpa [diagonal3, Matrix.vecMul_diagonal] using h⟩)
  invFun v := ⟨![0, v.1.val, v.2.val], by
    funext i
    fin_cases i
    · simp [diagonal3, Matrix.vecMul_diagonal]
    · simpa [diagonal3, Matrix.vecMul_diagonal] using v.1.property
    · simpa [diagonal3, Matrix.vecMul_diagonal] using v.2.property⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i
    · have h := congrFun v.property 0
      simpa [diagonal3, Matrix.vecMul_diagonal] using h.symm
    · rfl
    · rfl
  right_inv v := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl

lemma card_diagonal_kernel (D E : R) :
    Nat.card (RowKernel (diagonal3 D E)) = Nat.card (Ann D) * Nat.card (Ann E) := by
  rw [Nat.card_congr (diagonalKernelEquiv D E), Nat.card_prod]

def kernelEquivOfDiagonalForm {C D : Matrix (Fin 3) (Fin 3) R}
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * D *
      (Q : Matrix (Fin 3) (Fin 3) R)) : RowKernel C ≃ RowKernel D where
  toFun v := ⟨v.val ᵥ* P.val, by
    apply Matrix.vecMul_injective_of_isUnit Q.isUnit
    simpa only [Matrix.vecMul_vecMul, hC, Matrix.zero_vecMul] using v.property⟩
  invFun v := ⟨v.val ᵥ* (P⁻¹).val, by
    calc
      (v.val ᵥ* (P⁻¹).val) ᵥ* C =
          (((v.val ᵥ* (P⁻¹).val) ᵥ* P.val) ᵥ* D) ᵥ* Q.val := by
        simp only [Matrix.vecMul_vecMul, hC, Matrix.mul_assoc]
      _ = 0 := by
        have hp : (v.val ᵥ* (P⁻¹).val) ᵥ* P.val = v.val := by
          rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
        rw [hp, v.property, Matrix.zero_vecMul]⟩
  left_inv v := by
    apply Subtype.ext
    simp only [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  right_inv v := by
    apply Subtype.ext
    simp only [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]

lemma rowImage_index_of_diagonal_form [Finite R]
    (C : Matrix (Fin 3) (Fin 3) R) (D E : R)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonal3 D E *
      (Q : Matrix (Fin 3) (Fin 3) R)) :
    (rowImage C).index = Nat.card (Ann D) * Nat.card (Ann E) := by
  rw [rowImage_index_eq_card_kernel,
    Nat.card_congr (kernelEquivOfDiagonalForm P Q hC), card_diagonal_kernel]

def reduction (h : ℕ) : (Fin 3 → ℤ) →+ (Fin 3 → ZMod h) where
  toFun v i := (v i : ZMod h)
  map_zero' := by ext i; simp
  map_add' v w := by ext i; simp

lemma reduction_surjective (h : ℕ) : Function.Surjective (reduction h) := by
  intro v
  choose w hw using fun i : Fin 3 => ZMod.intCast_surjective (v i)
  exact ⟨w, funext hw⟩

def integerRowLattice (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    AddSubgroup (Fin 3 → ℤ) :=
  (rowImage C).comap (reduction h)

lemma integerRowLattice_index (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    (integerRowLattice h C).index = (rowImage C).index := by
  exact AddSubgroup.index_comap_of_surjective _ (reduction_surjective h)

theorem integerRowLattice_index_prime_power
    (B k b e : ℕ) [NeZero B] (hb : b ≤ k) (he : e ≤ k)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (B ^ k)))
    (hC : C = (P : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) *
      diagonal3 (R := ZMod (B ^ k)) (B ^ b) (B ^ e) *
      (Q : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))) :
    (integerRowLattice (B ^ k) C).index = B ^ b * B ^ e := by
  have hD : Nat.card (Ann (R := ZMod (B ^ k)) (B ^ b)) = B ^ b := by
    simpa only [Ann, mul_comm] using zmod_card_pow_mul_eq_zero B k b hb
  have hE : Nat.card (Ann (R := ZMod (B ^ k)) (B ^ e)) = B ^ e := by
    simpa only [Ann, mul_comm] using zmod_card_pow_mul_eq_zero B k e he
  rw [integerRowLattice_index, rowImage_index_of_diagonal_form C _ _ P Q hC, hD, hE]

lemma smul_mem_rowImage_diagonal (D E : R) (hDE : D ∣ E) (v : Fin 3 → R) :
    E • v ∈ rowImage (diagonal3 D E) := by
  obtain ⟨a, ha⟩ := hDE
  refine ⟨![E * v 0, a * v 1, v 2], ?_⟩
  change ![E * v 0, a * v 1, v 2] ᵥ* diagonal3 D E = E • v
  funext i
  fin_cases i <;> simp [diagonal3, Matrix.vecMul_diagonal, ha] <;> ring

lemma smul_mem_rowImage_of_diagonal_form
    (C : Matrix (Fin 3) (Fin 3) R) (D E : R) (hDE : D ∣ E)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonal3 D E *
      (Q : Matrix (Fin 3) (Fin 3) R)) (v : Fin 3 → R) :
    E • v ∈ rowImage C := by
  obtain ⟨w, hw⟩ := smul_mem_rowImage_diagonal D E hDE (v ᵥ* (Q⁻¹).val)
  change w ᵥ* diagonal3 D E = E • (v ᵥ* (Q⁻¹).val) at hw
  refine ⟨w ᵥ* (P⁻¹).val, ?_⟩
  change (w ᵥ* (P⁻¹).val) ᵥ* C = E • v
  calc
    (w ᵥ* (P⁻¹).val) ᵥ* C = (w ᵥ* diagonal3 D E) ᵥ* Q.val := by
      simp only [hC, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Units.inv_mul, one_mul]
    _ = (E • (v ᵥ* (Q⁻¹).val)) ᵥ* Q.val := by rw [hw]
    _ = E • v := by
      rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]

lemma rowImage_eq_rowSpan (C : Matrix (Fin 3) (Fin 3) R) :
    rowImage C = (Submodule.span R (Set.range C.row)).toAddSubgroup := by
  exact congrArg Submodule.toAddSubgroup (range_vecMulLinear C)

theorem nsmul_mem_integerRowLattice_prime_power
    (B k b e : ℕ) (hbe : b ≤ e)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (B ^ k)))
    (hC : C = (P : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) *
      diagonal3 (R := ZMod (B ^ k)) (B ^ b) (B ^ e) *
      (Q : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))) (v : Fin 3 → ℤ) :
    (B ^ e) • v ∈ integerRowLattice (B ^ k) C := by
  change reduction (B ^ k) ((B ^ e) • v) ∈ rowImage C
  have hv := smul_mem_rowImage_of_diagonal_form C
    (B ^ b : ZMod (B ^ k)) (B ^ e : ZMod (B ^ k))
    (pow_dvd_pow (B : ZMod (B ^ k)) hbe) P Q hC (reduction (B ^ k) v)
  have hcast : reduction (B ^ k) ((B ^ e) • v) =
      (B ^ e : ZMod (B ^ k)) • reduction (B ^ k) v := by
    ext i
    simp [reduction, nsmul_eq_mul]
  rw [hcast]
  exact hv

instance integerRowLattice_finiteIndex (h : ℕ) [NeZero h]
    (C : Matrix (Fin 3) (Fin 3) (ZMod h)) : (integerRowLattice h C).FiniteIndex where
  index_ne_zero := by
    rw [integerRowLattice_index]
    exact AddSubgroup.FiniteIndex.index_ne_zero

theorem integerRowLattice_finrank (h : ℕ) [NeZero h]
    (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    Module.finrank ℤ (integerRowLattice h C) = 3 := by
  simpa using AddSubgroup.finrank_eq_of_finiteIndex (integerRowLattice h C)

lemma rowImage_left_unit (C : Matrix (Fin 3) (Fin 3) R)
    (P : Matrix.GeneralLinearGroup (Fin 3) R) :
    rowImage ((P : Matrix (Fin 3) (Fin 3) R) * C) = rowImage C := by
  ext v
  constructor
  · rintro ⟨w, hw⟩
    change w ᵥ* (P.val * C) = v at hw
    refine ⟨w ᵥ* P.val, ?_⟩
    change (w ᵥ* P.val) ᵥ* C = v
    simpa only [Matrix.vecMul_vecMul] using hw
  · rintro ⟨w, hw⟩
    change w ᵥ* C = v at hw
    refine ⟨w ᵥ* (P⁻¹).val, ?_⟩
    change (w ᵥ* (P⁻¹).val) ᵥ* (P.val * C) = v
    simpa only [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Units.inv_mul, one_mul] using hw

lemma row_mem_integerRowLattice_of_reduction_eq (h : ℕ)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (C G : Matrix (Fin 3) (Fin 3) (ZMod h))
    (hA : A.map (Int.castRingHom (ZMod h)) = G * C) (i : Fin 3) :
    A.row i ∈ integerRowLattice h C := by
  change reduction h (A.row i) ∈ rowImage C
  refine ⟨G.row i, ?_⟩
  have hrow := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod h) => M.row i) hA
  exact hrow.symm

end Problem355.RowLattice

end

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.RankOneMinors`. -/

namespace OAI


namespace Problem355.UnitPivot

variable {R : Type*} [CommRing R]
variable {m n : Type*}

def MinorsVanish (A : Matrix m n R) : Prop :=
  ∀ i k j l, A i j * A k l = A i l * A k j

theorem entry_eq_of_pivot_minor (A : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R)) (i : m) (j : n)
    (hminor : A p q * A i j = A i q * A p j) :
    A i j = A i q * (↑(u⁻¹) : R) * A p j := by
  calc
    A i j = (↑(u⁻¹) : R) * ((u : R) * A i j) := by simp
    _ = (↑(u⁻¹) : R) * (A i q * A p j) := by rw [← hp, hminor]
    _ = A i q * (↑(u⁻¹) : R) * A p j := by ring

theorem minorsVanish_iff_pivot (A : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R)) :
    MinorsVanish A ↔ ∀ i j, A p q * A i j = A i q * A p j := by
  constructor
  · intro h i j
    simpa [mul_comm] using h p i q j
  · intro h i k j l
    rw [entry_eq_of_pivot_minor A p q u hp i j (h i j),
      entry_eq_of_pivot_minor A p q u hp k l (h k l),
      entry_eq_of_pivot_minor A p q u hp i l (h i l),
      entry_eq_of_pivot_minor A p q u hp k j (h k j)]
    ring

theorem minorsVanish_iff_entries (A : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R)) :
    MinorsVanish A ↔
      ∀ i j, A i j = A i q * (↑(u⁻¹) : R) * A p j := by
  constructor
  · intro h i j
    exact entry_eq_of_pivot_minor A p q u hp i j
      ((minorsVanish_iff_pivot A p q u hp).mp h i j)
  · intro h i k j l
    rw [h i j, h k l, h i l, h k j]
    ring

theorem eq_of_pivot_row_column (A C : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R))
    (hA : MinorsVanish A) (hC : MinorsVanish C)
    (hrow : ∀ j, A p j = C p j) (hcol : ∀ i, A i q = C i q) :
    A = C := by
  have hpC : C p q = (u : R) := (hrow q).symm.trans hp
  ext i j
  rw [(minorsVanish_iff_entries A p q u hp).mp hA i j,
    (minorsVanish_iff_entries C p q u hpC).mp hC i j,
    hcol i, hrow j]

end Problem355.UnitPivot

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.MinorInvariant`. -/

namespace OAI


namespace Problem355.UnitPivot

open Matrix

variable {R : Type*} [CommRing R]
variable {m n l : Type*}

theorem MinorsVanish.mul_left [Fintype m]
    {A : Matrix m n R} (hA : MinorsVanish A) (P : Matrix l m R) :
    MinorsVanish (P * A) := by
  intro i k j t
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  calc
    (P i b * A b j) * (P k a * A a t) =
        (P i b * P k a) * (A b j * A a t) := by ring
    _ = (P i b * P k a) * (A b t * A a j) := by rw [hA b a j t]
    _ = (P i b * A b t) * (P k a * A a j) := by ring

theorem minorsVanish_transpose_iff (A : Matrix m n R) :
    MinorsVanish A.transpose ↔ MinorsVanish A := by
  constructor <;> intro h i k j t
  · simpa only [Matrix.transpose_apply, mul_comm] using h j t i k
  · simpa only [Matrix.transpose_apply, mul_comm] using h j t i k

theorem MinorsVanish.mul_right [Fintype n]
    {A : Matrix m n R} (hA : MinorsVanish A) (Q : Matrix n l R) :
    MinorsVanish (A * Q) := by
  apply (minorsVanish_transpose_iff _).mp
  rw [Matrix.transpose_mul]
  exact ((minorsVanish_transpose_iff A).mpr hA).mul_left Q.transpose

theorem minorsVanish_unit_mul_iff [Fintype m] [DecidableEq m]
    (P : Matrix.GeneralLinearGroup m R) (A : Matrix m n R) :
    MinorsVanish ((P : Matrix m m R) * A) ↔ MinorsVanish A := by
  constructor
  · intro h
    have hh := h.mul_left (↑(P⁻¹) : Matrix m m R)
    simpa only [← Matrix.mul_assoc, P.inv_mul, Matrix.one_mul] using hh
  · exact fun h => h.mul_left _

theorem minorsVanish_mul_unit_iff [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (Q : Matrix.GeneralLinearGroup n R) :
    MinorsVanish (A * (Q : Matrix n n R)) ↔ MinorsVanish A := by
  constructor
  · intro h
    have hh := h.mul_right (↑(Q⁻¹) : Matrix n n R)
    simpa only [Matrix.mul_assoc, Q.mul_inv, Matrix.mul_one] using hh
  · exact fun h => h.mul_right _

theorem minorsVanish_equivalent_iff [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (P : Matrix.GeneralLinearGroup m R) (Q : Matrix.GeneralLinearGroup n R)
    (A : Matrix m n R) :
    MinorsVanish ((P : Matrix m m R) * A * (Q : Matrix n n R)) ↔
      MinorsVanish A := by
  rw [minorsVanish_mul_unit_iff, minorsVanish_unit_mul_iff]

theorem minorsVanish_diagonal_three_iff (D E : R) :
    MinorsVanish (Matrix.diagonal ![1, D, E]) ↔ D = 0 ∧ E = 0 := by
  rw [minorsVanish_iff_pivot _ 0 0 (1 : Rˣ) (by simp)]
  constructor
  · intro h
    exact ⟨by simpa using h 1 1, by simpa using h 2 2⟩
  · rintro ⟨rfl, rfl⟩ i j
    fin_cases i <;> fin_cases j <;> simp

theorem minorsVanish_diagonal_prime_power_iff
    {p b e j : ℕ} (hp : p.Prime) (hbe : b ≤ e) :
    MinorsVanish (Matrix.diagonal
      ![1, ((p ^ b : ℕ) : ZMod (p ^ j)), ((p ^ e : ℕ) : ZMod (p ^ j))]) ↔
      j ≤ b := by
  rw [minorsVanish_diagonal_three_iff]
  simp only [ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  omega

theorem minorsVanish_map_of_diagonal_form_iff
    {S : Type*} [CommRing S] (f : R →+* S)
    (D E : R) (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (C : Matrix (Fin 3) (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * Matrix.diagonal ![1, D, E] *
      (Q : Matrix (Fin 3) (Fin 3) R)) :
    MinorsVanish (C.map f) ↔ f D = 0 ∧ f E = 0 := by
  have hd : (Matrix.diagonal ![1, D, E]).map f = Matrix.diagonal ![1, f D, f E] := by
    rw [Matrix.diagonal_map (map_zero f)]
    congr 1
    funext i
    fin_cases i <;> simp
  have hmap : C.map f =
      (Matrix.GeneralLinearGroup.map f P : Matrix (Fin 3) (Fin 3) S) *
        Matrix.diagonal ![1, f D, f E] *
        (Matrix.GeneralLinearGroup.map f Q : Matrix (Fin 3) (Fin 3) S) := by
    rw [hC, Matrix.map_mul, Matrix.map_mul]
    rw [hd]
    rfl
  rw [hmap, minorsVanish_equivalent_iff, minorsVanish_diagonal_three_iff]

theorem minorsVanish_reduce_prime_power_iff
    {p k b e j : ℕ} (hp : p.Prime) (hbe : b ≤ e) (hjk : j ≤ k)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))
    (hC : C = (P : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) *
      Matrix.diagonal ![1, ((p ^ b : ℕ) : ZMod (p ^ k)),
        ((p ^ e : ℕ) : ZMod (p ^ k))] *
      (Q : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))) :
    MinorsVanish (C.map (ZMod.castHom (Nat.pow_dvd_pow p hjk) (ZMod (p ^ j)))) ↔
      j ≤ b := by
  rw [minorsVanish_map_of_diagonal_form_iff _ _ _ P Q C hC]
  simp only [map_natCast, ZMod.natCast_eq_zero_iff,
    Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  omega

theorem smaller_exponent_eq_of_diagonal_forms
    {p k b₁ e₁ b₂ e₂ : ℕ} (hp : p.Prime)
    (hbe₁ : b₁ ≤ e₁) (he₁ : e₁ ≤ k) (hbe₂ : b₂ ≤ e₂) (he₂ : e₂ ≤ k)
    (P₁ Q₁ P₂ Q₂ : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))
    (hC₁ : C = (P₁ : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) *
      Matrix.diagonal ![1, ((p ^ b₁ : ℕ) : ZMod (p ^ k)),
        ((p ^ e₁ : ℕ) : ZMod (p ^ k))] *
      (Q₁ : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))))
    (hC₂ : C = (P₂ : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) *
      Matrix.diagonal ![1, ((p ^ b₂ : ℕ) : ZMod (p ^ k)),
        ((p ^ e₂ : ℕ) : ZMod (p ^ k))] *
      (Q₂ : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))) : b₁ = b₂ := by
  apply Nat.le_antisymm
  · exact (minorsVanish_reduce_prime_power_iff hp hbe₂ (hbe₁.trans he₁)
      P₂ Q₂ C hC₂).mp
      ((minorsVanish_reduce_prime_power_iff hp hbe₁ (hbe₁.trans he₁)
        P₁ Q₁ C hC₁).mpr le_rfl)
  · exact (minorsVanish_reduce_prime_power_iff hp hbe₁ (hbe₂.trans he₂)
      P₁ Q₁ C hC₁).mp
      ((minorsVanish_reduce_prime_power_iff hp hbe₂ (hbe₂.trans he₂)
        P₂ Q₂ C hC₂).mpr le_rfl)

end Problem355.UnitPivot

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.PrimePowerFactors`. -/

namespace OAI


namespace Problem355.PrimePowerFactors

theorem exists_pow_mul_unit {p : ℕ} (hp : p.Prime) (k : ℕ)
    (x : ZMod (p ^ k)) :
    ∃ e ≤ k, ∃ u : (ZMod (p ^ k))ˣ,
      x = (p : ZMod (p ^ k)) ^ e * (u : ZMod (p ^ k)) := by
  obtain ⟨d, hd, v, hv, hx⟩ := ZMod.eq_unit_mul_divisor x
  obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  obtain ⟨u, rfl⟩ := hv
  exact ⟨e, he, u, by simpa [Nat.cast_pow, mul_comm] using hx⟩

theorem exists_least_power_factor {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℕ} (hp : p.Prime) (k : ℕ) (x : ι → ZMod (p ^ k)) :
    ∃ i : ι, ∃ e ≤ k, ∃ u : (ZMod (p ^ k))ˣ,
      x i = (p : ZMod (p ^ k)) ^ e * (u : ZMod (p ^ k)) ∧
      ∀ j, (p : ZMod (p ^ k)) ^ e ∣ x j := by
  classical
  choose e he u hu using fun i => exists_pow_mul_unit hp k (x i)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  refine ⟨i, e i, he i, u i, hu i, ?_⟩
  intro j
  rw [hu j]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (hmin j (Finset.mem_univ j))) _

theorem exists_dvd_all {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℕ} (hp : p.Prime) (k : ℕ) (x : ι → ZMod (p ^ k)) :
    ∃ i : ι, ∀ j, x i ∣ x j := by
  obtain ⟨i, e, he, u, hu, hdiv⟩ := exists_least_power_factor hp k x
  refine ⟨i, fun j => ?_⟩
  rw [hu]
  obtain ⟨z, hz⟩ := hdiv j
  refine ⟨(↑(u⁻¹) : ZMod (p ^ k)) * z, ?_⟩
  simpa [mul_assoc] using hz

theorem pow_dvd_pow_iff {p : ℕ} (hp : p.Prime) {k b e : ℕ}
    (hb : b ≤ k) :
    ((p : ZMod (p ^ k)) ^ b ∣ (p : ZMod (p ^ k)) ^ e) ↔ b ≤ e := by
  constructor
  · intro hd
    by_contra hbe
    have heb : e + 1 ≤ b := by omega
    have hek : e + 1 ≤ k := heb.trans hb
    let f : ZMod (p ^ k) →+* ZMod (p ^ (e + 1)) :=
      ZMod.castHom (pow_dvd_pow p hek) (ZMod (p ^ (e + 1)))
    have hzero : (p : ZMod (p ^ (e + 1))) ^ b = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p heb
    obtain ⟨z, hz⟩ := hd
    have hcast := congrArg f hz
    have hsmallzero : (p : ZMod (p ^ (e + 1))) ^ e = 0 := by
      simpa only [map_pow, map_natCast, map_mul, hzero, zero_mul] using hcast
    have hnat : p ^ (e + 1) ∣ p ^ e := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa only [Nat.cast_pow] using hsmallzero
    have hbad := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hnat
    omega
  · exact fun hbe => pow_dvd_pow _ hbe

theorem pow_dvd_pow_mul_unit_iff {p : ℕ} (hp : p.Prime) {k b e : ℕ}
    (hb : b ≤ k) (u : (ZMod (p ^ k))ˣ) :
    ((p : ZMod (p ^ k)) ^ b ∣ (p : ZMod (p ^ k)) ^ e * ↑u) ↔ b ≤ e := by
  rw [← pow_dvd_pow_iff hp hb]
  constructor
  · intro hd
    simpa [mul_assoc] using dvd_mul_of_dvd_left hd (↑(u⁻¹) : ZMod (p ^ k))
  · exact fun hd => dvd_mul_of_dvd_left hd _

theorem exists_ordered_factors {p : ℕ} (hp : p.Prime) (k : ℕ)
    (x y : ZMod (p ^ k)) (hxy : x ∣ y) :
    ∃ b e : ℕ, b ≤ e ∧ e ≤ k ∧
      ∃ u v : (ZMod (p ^ k))ˣ,
        x = (p : ZMod (p ^ k)) ^ b * ↑u ∧
        y = (p : ZMod (p ^ k)) ^ e * ↑v := by
  obtain ⟨b, hb, u, hx⟩ := exists_pow_mul_unit hp k x
  obtain ⟨e, he, v, hy⟩ := exists_pow_mul_unit hp k y
  refine ⟨b, e, ?_, he, u, v, hx, hy⟩
  apply (pow_dvd_pow_mul_unit_iff hp hb v).mp
  rw [← hy]
  apply dvd_trans ?_ hxy
  rw [hx]
  exact dvd_mul_right _ _

end Problem355.PrimePowerFactors

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.DividingPivot`. -/

namespace OAI


namespace Problem355.DividingPivot

variable {R : Type*} [CommRing R]

def lowerShear (t : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, 0; -t, 1]
  inv := !![1, 0; t, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

def upperShear (s : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, -s; 0, 1]
  inv := !![1, s; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem reduce_dividing_pivot (C : Matrix (Fin 2) (Fin 2) R) (s t : R)
    (hs : C 0 1 = C 0 0 * s) (ht : C 1 0 = t * C 0 0) :
    (lowerShear t : Matrix (Fin 2) (Fin 2) R) * C *
      (upperShear s : Matrix (Fin 2) (Fin 2) R) =
        Matrix.diagonal ![C 0 0, C 1 1 - t * C 0 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerShear, upperShear, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_succ, hs, ht]
  ring

theorem divides_remaining_pivot (C : Matrix (Fin 2) (Fin 2) R) (t : R)
    (hb : C 0 0 ∣ C 0 1) (hd : C 0 0 ∣ C 1 1) :
    C 0 0 ∣ C 1 1 - t * C 0 1 :=
  dvd_sub hd (dvd_mul_of_dvd_right hb t)

theorem undo_reduction {M : Type*} [Monoid M] (P Q : Mˣ) (C D : M)
    (h : (P : M) * C * (Q : M) = D) :
    C = (P⁻¹ : Mˣ) * D * (Q⁻¹ : Mˣ) := by
  rw [← h]
  simp [← mul_assoc]

theorem exists_dividing_pivot_factorization (C : Matrix (Fin 2) (Fin 2) R)
    (h : ∀ i j, C 0 0 ∣ C i j) :
    ∃ (d : R) (P Q : (Matrix (Fin 2) (Fin 2) R)ˣ),
      C 0 0 ∣ d ∧
      C = (P : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![C 0 0, d] *
        (Q : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨s, hs⟩ := h 0 1
  obtain ⟨t, ht⟩ := h 1 0
  refine ⟨C 1 1 - t * C 0 1, (lowerShear t)⁻¹, (upperShear s)⁻¹,
    divides_remaining_pivot C t (h 0 1) (h 1 1), ?_⟩
  exact undo_reduction _ _ _ _
    (reduce_dividing_pivot C s t hs (by simpa [mul_comm] using ht))

end Problem355.DividingPivot

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.TwoByTwoPivot`. -/

namespace OAI

namespace Problem355.TwoByTwoPivot
variable {R : Type*} [CommRing R]
def swapUnit : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
def pivotUnit (i : Fin 2) : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  if i = 0 then 1 else swapUnit
theorem pivotUnit_mul_apply (A : Matrix (Fin 2) (Fin 2) R) (i a b : Fin 2) :
    ((pivotUnit (R := R) i : Matrix (Fin 2) (Fin 2) R) * A) a b =
      A (Equiv.swap 0 i a) b := by
  fin_cases i <;> fin_cases a <;>
    simp [pivotUnit, swapUnit, Matrix.mul_apply, Fin.sum_univ_two]
theorem mul_pivotUnit_apply (A : Matrix (Fin 2) (Fin 2) R) (j a b : Fin 2) :
    (A * (pivotUnit (R := R) j : Matrix (Fin 2) (Fin 2) R)) a b =
      A a (Equiv.swap 0 j b) := by
  fin_cases j <;> fin_cases b <;>
    simp [pivotUnit, swapUnit, Matrix.mul_apply, Fin.sum_univ_two]
theorem move_pivot_apply (A : Matrix (Fin 2) (Fin 2) R) (i j a b : Fin 2) :
    ((pivotUnit (R := R) i : Matrix (Fin 2) (Fin 2) R) * A *
      (pivotUnit (R := R) j : Matrix (Fin 2) (Fin 2) R)) a b =
      A (Equiv.swap 0 i a) (Equiv.swap 0 j b) := by
  rw [mul_pivotUnit_apply, pivotUnit_mul_apply]
theorem move_dividing_entry (A : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2)
    (h : ∀ a b, A i j ∣ A a b) :
    ∃ P Q : (Matrix (Fin 2) (Fin 2) R)ˣ,
      ((P : Matrix (Fin 2) (Fin 2) R) * A * Q) 0 0 = A i j ∧
      ∀ a b, ((P : Matrix (Fin 2) (Fin 2) R) * A * Q) 0 0 ∣
        ((P : Matrix (Fin 2) (Fin 2) R) * A * Q) a b := by
  refine ⟨pivotUnit i, pivotUnit j, ?_, ?_⟩
  · simp only [move_pivot_apply, Equiv.swap_apply_left]
  · intro a b
    simpa only [move_pivot_apply, Equiv.swap_apply_left] using
      h (Equiv.swap 0 i a) (Equiv.swap 0 j b)
end Problem355.TwoByTwoPivot

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.TwoByTwoSmith`. -/

namespace OAI


namespace Problem355.TwoByTwoSmith
variable {R : Type*} [CommRing R]

def diagonalUnit (u v : Rˣ) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := Matrix.diagonal ![(u : R), (v : R)]
  inv := Matrix.diagonal ![(↑(u⁻¹) : R), (↑(v⁻¹) : R)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply]

theorem diagonal_factor (x y : R) (u v : Rˣ) :
    Matrix.diagonal ![x * ↑u, y * ↑v] =
      Matrix.diagonal ![x, y] * (diagonalUnit u v : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalUnit, Matrix.mul_apply, Matrix.diagonal_apply]

theorem exists_ordered_diagonal (A : Matrix (Fin 2) (Fin 2) R)
    (h : ∃ i j, ∀ a b, A i j ∣ A a b) :
    ∃ (x y : R) (P Q : (Matrix (Fin 2) (Fin 2) R)ˣ),
      x ∣ y ∧ A = (P : Matrix (Fin 2) (Fin 2) R) *
        Matrix.diagonal ![x, y] * (Q : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨i, j, hij⟩ := h
  obtain ⟨S, T, hpivot, hdiv⟩ := TwoByTwoPivot.move_dividing_entry A i j hij
  let C := (S : Matrix (Fin 2) (Fin 2) R) * A * (T : Matrix (Fin 2) (Fin 2) R)
  obtain ⟨d, P, Q, hd, hfac⟩ := DividingPivot.exists_dividing_pivot_factorization C hdiv
  refine ⟨C 0 0, d, S⁻¹ * P, Q * T⁻¹, hd, ?_⟩
  have hu := DividingPivot.undo_reduction S T A
    ((P : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![C 0 0, d] * Q) hfac
  simpa only [Units.val_mul, mul_assoc] using hu

theorem exists_prime_power_diagonal {p : ℕ} (hp : p.Prime) (k : ℕ)
    (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) :
    ∃ b e : ℕ, b ≤ e ∧ e ≤ k ∧
      ∃ P Q : (Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))ˣ,
        A = (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) *
          Matrix.diagonal ![(p : ZMod (p ^ k)) ^ b, (p : ZMod (p ^ k)) ^ e] *
          (Q : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) := by
  obtain ⟨ij, hij⟩ := PrimePowerFactors.exists_dvd_all hp k
    (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2)
  obtain ⟨x, y, P, Q, hxy, hfac⟩ := exists_ordered_diagonal A
    ⟨ij.1, ij.2, fun a b => hij (a, b)⟩
  obtain ⟨b, e, hbe, hek, u, v, hx, hy⟩ :=
    PrimePowerFactors.exists_ordered_factors hp k x y hxy
  refine ⟨b, e, hbe, hek, P, diagonalUnit u v * Q, ?_⟩
  rw [hx, hy, diagonal_factor] at hfac
  simpa only [Units.val_mul, mul_assoc] using hfac

end Problem355.TwoByTwoSmith

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.PivotAssembly`. -/

namespace OAI


namespace Problem355.PivotAssembly

open Matrix

variable {R : Type*} [CommRing R]

theorem exists_unit_pivot_reduction
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) R,
      IsUnit P.det ∧ IsUnit Q.det ∧
      ∃ a b c d : R, P * C * Q = !![1, 0, 0; 0, a, b; 0, c, d] := by
  obtain ⟨u, hu⟩ := h
  let v : R := ↑u⁻¹
  have huv : C 0 0 * v = 1 := by simp [v, ← hu]
  have hvu : v * C 0 0 = 1 := by simp [v, ← hu]
  have hvux (x : R) : v * (C 0 0 * x) = x := by rw [← mul_assoc, hvu, one_mul]
  let P : Matrix (Fin 3) (Fin 3) R :=
    !![v, 0, 0; -(C 1 0 * v), 1, 0; -(C 2 0 * v), 0, 1]
  let Q : Matrix (Fin 3) (Fin 3) R :=
    !![1, -(v * C 0 1), -(v * C 0 2); 0, 1, 0; 0, 0, 1]
  refine ⟨P, Q, ?_, ?_,
    C 1 1 - C 1 0 * v * C 0 1,
    C 1 2 - C 1 0 * v * C 0 2,
    C 2 1 - C 2 0 * v * C 0 1,
    C 2 2 - C 2 0 * v * C 0 2, ?_⟩
  · simp [P, v, Matrix.det_fin_three]
  · simp [Q, Matrix.det_fin_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, add_mul,
        mul_assoc, hvu] <;> ring_nf <;>
      simp [pow_two, mul_assoc, hvux] <;> ring

def embedTwo (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 0, A 0 0, A 0 1; 0, A 1 0, A 1 1]

theorem embedTwo_mul (A B : Matrix (Fin 2) (Fin 2) R) :
    embedTwo (A * B) = embedTwo A * embedTwo B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embedTwo, Matrix.mul_apply, Fin.sum_univ_succ]

theorem det_embedTwo (A : Matrix (Fin 2) (Fin 2) R) :
    (embedTwo A).det = A.det := by
  simp [embedTwo, Matrix.det_fin_three, Matrix.det_fin_two]

theorem embedTwo_diagonal (a b : R) :
    embedTwo (Matrix.diagonal ![a, b]) = Matrix.diagonal ![1, a, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedTwo, Matrix.diagonal]

theorem exists_diagonal_of_two_by_two (rel : R → R → Prop)
    (hdiag : ∀ A : Matrix (Fin 2) (Fin 2) R,
      ∃ P Q : Matrix (Fin 2) (Fin 2) R,
        IsUnit P.det ∧ IsUnit Q.det ∧ ∃ a b : R,
          rel a b ∧ P * A * Q = Matrix.diagonal ![a, b])
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) R,
      IsUnit P.det ∧ IsUnit Q.det ∧ ∃ a b : R,
        rel a b ∧ P * C * Q = Matrix.diagonal ![1, a, b] := by
  obtain ⟨P, Q, hP, hQ, a, b, c, d, hblock⟩ := exists_unit_pivot_reduction C h
  let A : Matrix (Fin 2) (Fin 2) R := !![a, b; c, d]
  obtain ⟨P', Q', hP', hQ', x, y, hxy, heq⟩ := hdiag A
  refine ⟨embedTwo P' * P, Q * embedTwo Q', ?_, ?_, x, y, hxy, ?_⟩
  · rw [Matrix.det_mul, det_embedTwo]
    exact hP'.mul hP
  · rw [Matrix.det_mul, det_embedTwo]
    exact hQ.mul hQ'
  · calc
      (embedTwo P' * P) * C * (Q * embedTwo Q') =
          embedTwo P' * (P * C * Q) * embedTwo Q' := by noncomm_ring
      _ = embedTwo P' * embedTwo A * embedTwo Q' := by rw [hblock]; rfl
      _ = embedTwo (P' * A * Q') := by rw [embedTwo_mul, embedTwo_mul]
      _ = Matrix.diagonal ![1, x, y] := by rw [heq, embedTwo_diagonal]

theorem factorization_of_reduction {n : Type*} [Fintype n] [DecidableEq n]
    (C D P Q : Matrix n n R) (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (h : P * C * Q = D) :
    ∃ U V : Matrix.GeneralLinearGroup n R,
      C = (U : Matrix n n R) * D * (V : Matrix n n R) := by
  obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det P).2 hP
  obtain ⟨v, rfl⟩ := (Matrix.isUnit_iff_isUnit_det Q).2 hQ
  refine ⟨u⁻¹, v⁻¹, ?_⟩
  rw [← h]
  calc
    C = ((↑u⁻¹ : Matrix n n R) * ↑u) * C * (↑v * ↑v⁻¹) := by simp
    _ = ↑u⁻¹ * (↑u * C * ↑v) * ↑v⁻¹ := by noncomm_ring

theorem exists_factorization_of_two_by_two (rel : R → R → Prop)
    (hdiag : ∀ A : Matrix (Fin 2) (Fin 2) R,
      ∃ P Q : Matrix (Fin 2) (Fin 2) R,
        IsUnit P.det ∧ IsUnit Q.det ∧ ∃ a b : R,
          rel a b ∧ P * A * Q = Matrix.diagonal ![a, b])
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ U V : Matrix.GeneralLinearGroup (Fin 3) R, ∃ a b : R,
      rel a b ∧ C = (U : Matrix (Fin 3) (Fin 3) R) *
        Matrix.diagonal ![1, a, b] * (V : Matrix (Fin 3) (Fin 3) R) := by
  obtain ⟨P, Q, hP, hQ, a, b, hab, heq⟩ :=
    exists_diagonal_of_two_by_two rel hdiag C h
  obtain ⟨U, V, hUV⟩ := factorization_of_reduction C _ P Q hP hQ heq
  exact ⟨U, V, a, b, hab, hUV⟩

theorem exists_factorization_of_two_by_two_units (rel : R → R → Prop)
    (hdiag : ∀ A : Matrix (Fin 2) (Fin 2) R,
      ∃ P Q : Matrix.GeneralLinearGroup (Fin 2) R, ∃ a b : R,
        rel a b ∧ A = (P : Matrix (Fin 2) (Fin 2) R) *
          Matrix.diagonal ![a, b] * (Q : Matrix (Fin 2) (Fin 2) R))
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ U V : Matrix.GeneralLinearGroup (Fin 3) R, ∃ a b : R,
      rel a b ∧ C = (U : Matrix (Fin 3) (Fin 3) R) *
        Matrix.diagonal ![1, a, b] * (V : Matrix (Fin 3) (Fin 3) R) := by
  apply exists_factorization_of_two_by_two rel ?_ C h
  intro A
  obtain ⟨P, Q, a, b, hab, heq⟩ := hdiag A
  refine ⟨↑P⁻¹, ↑Q⁻¹, Matrix.isUnits_det_units P⁻¹,
    Matrix.isUnits_det_units Q⁻¹, a, b, hab, ?_⟩
  rw [heq]
  simp [← Matrix.mul_assoc]

end Problem355.PivotAssembly

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.PrimePowerData`. -/

namespace OAI


namespace Problem355

structure PrimePowerData (p k : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) where
  b : ℕ
  e : ℕ
  b_le_e : b ≤ e
  e_le_k : e ≤ k
  left : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))
  right : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))
  diagonalization : C = (left : Matrix _ _ _) *
    Matrix.diagonal ![1, ((p ^ b : ℕ) : ZMod (p ^ k)),
      ((p ^ e : ℕ) : ZMod (p ^ k))] * (right : Matrix _ _ _)

namespace PrimePowerData

variable {p k : ℕ} {C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))}

theorem nonempty_of_unit (hp : p.Prime) (hunit : IsUnit (C 0 0)) :
    Nonempty (PrimePowerData p k C) := by
  let rel : ZMod (p ^ k) → ZMod (p ^ k) → Prop := fun x y =>
    ∃ b e : ℕ, b ≤ e ∧ e ≤ k ∧
      x = (p : ZMod (p ^ k)) ^ b ∧ y = (p : ZMod (p ^ k)) ^ e
  have hdiag : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)),
      ∃ P Q : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ k)),
      ∃ x y : ZMod (p ^ k), rel x y ∧
        A = (P : Matrix _ _ _) * Matrix.diagonal ![x, y] * (Q : Matrix _ _ _) := by
    intro A
    obtain ⟨b, e, hbe, hek, P, Q, hA⟩ := TwoByTwoSmith.exists_prime_power_diagonal hp k A
    exact ⟨P, Q, _, _, ⟨b, e, hbe, hek, rfl, rfl⟩, hA⟩
  obtain ⟨P, Q, x, y, hrel, hC⟩ :=
    PivotAssembly.exists_factorization_of_two_by_two_units rel hdiag C hunit
  obtain ⟨b, e, hbe, hek, hx, hy⟩ := hrel
  refine ⟨⟨b, e, hbe, hek, P, Q, ?_⟩⟩
  rw [hx, hy] at hC
  simpa only [Nat.cast_pow] using hC

noncomputable def ofUnit (hp : p.Prime) (hunit : IsUnit (C 0 0)) :
    PrimePowerData p k C :=
  Classical.choice (nonempty_of_unit hp hunit)

lemma b_le_k (d : PrimePowerData p k C) : d.b ≤ k :=
  d.b_le_e.trans d.e_le_k

theorem row_lattice_index (d : PrimePowerData p k C) (hp : p ≠ 0) :
    (RowLattice.integerRowLattice (p ^ k) C).index = p ^ d.b * p ^ d.e := by
  let : NeZero p := ⟨hp⟩
  apply RowLattice.integerRowLattice_index_prime_power p k d.b d.e
    d.b_le_k d.e_le_k C d.left d.right
  simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization

theorem multiple_mem_row_lattice (d : PrimePowerData p k C) (v : Fin 3 → ℤ) :
    (p ^ d.e) • v ∈ RowLattice.integerRowLattice (p ^ k) C := by
  apply RowLattice.nsmul_mem_integerRowLattice_prime_power p k d.b d.e
    d.b_le_e C d.left d.right _ v
  simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization

theorem orbit_lower_bound (d : PrimePowerData p k C) (hp : p.Prime) (hk : 0 < k) :
    (21 / 64 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 8 /
      (((p ^ d.b : ℕ) : ℝ) ^ 3 * ((p ^ d.e : ℕ) : ℝ) ^ 2) ≤
        (Nat.card (Section04Orbit.slOrbit C) : ℝ) :=
  Section04Orbit.slOrbit_lower_bound hp hk d.b_le_k d.e_le_k
    C d.left d.right d.diagonalization

theorem minors_vanish_iff (d : PrimePowerData p k C) (hp : p.Prime)
    {j : ℕ} (hj : j ≤ k) :
    UnitPivot.MinorsVanish
      (C.map (ZMod.castHom (Nat.pow_dvd_pow p hj) (ZMod (p ^ j)))) ↔ j ≤ d.b :=
  UnitPivot.minorsVanish_reduce_prime_power_iff hp d.b_le_e hj
    d.left d.right C d.diagonalization

theorem b_unique (d d' : PrimePowerData p k C) (hp : p.Prime) : d.b = d'.b := by
  apply Nat.le_antisymm
  · exact (d'.minors_vanish_iff hp d.b_le_k).mp
      ((d.minors_vanish_iff hp d.b_le_k).mpr le_rfl)
  · exact (d.minors_vanish_iff hp d'.b_le_k).mp
      ((d'.minors_vanish_iff hp d'.b_le_k).mpr le_rfl)

theorem e_unique (d d' : PrimePowerData p k C) (hp : p.Prime) : d.e = d'.e := by
  have hindex := (d.row_lattice_index hp.ne_zero).symm.trans
    (d'.row_lattice_index hp.ne_zero)
  rw [d.b_unique d' hp] at hindex
  exact Nat.pow_right_injective hp.two_le
    (Nat.mul_left_cancel (pow_pos hp.pos _) hindex)

end PrimePowerData

end Problem355

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.DiagonalKernel`. -/

namespace OAI


namespace Problem355.DiagonalKernel

open scoped BigOperators Matrix

variable {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]

abbrev Kernel (A : Matrix ι ι R) := {x : ι → R // A.mulVec x = 0}

def diagonalKernelEquiv (d : ι → R) :
    Kernel (Matrix.diagonal d) ≃ (∀ i, {x : R // d i * x = 0}) where
  toFun x i := ⟨x.1 i, by
    have h := congrFun x.2 i
    simpa only [Matrix.mulVec_diagonal, Pi.zero_apply] using h⟩
  invFun x := ⟨fun i => (x i).1, by
    funext i
    simpa only [Matrix.mulVec_diagonal, Pi.zero_apply] using (x i).2⟩
  left_inv x := by rfl
  right_inv x := by rfl

def unitMulVecEquiv (Q : (Matrix ι ι R)ˣ) : (ι → R) ≃ (ι → R) where
  toFun := (Q : Matrix ι ι R).mulVec
  invFun := ((Q⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R).mulVec
  left_inv x := by
    rw [Matrix.mulVec_mulVec]
    simp
  right_inv x := by
    rw [Matrix.mulVec_mulVec]
    simp

def changeKernelEquiv (A : Matrix ι ι R) (P Q : (Matrix ι ι R)ˣ) :
    Kernel ((P : Matrix ι ι R) * A * (Q : Matrix ι ι R)) ≃ Kernel A := by
  apply Equiv.subtypeEquiv (unitMulVecEquiv Q)
  intro x
  change (((P : Matrix ι ι R) * A * (Q : Matrix ι ι R)).mulVec x = 0) ↔
    A.mulVec ((Q : Matrix ι ι R).mulVec x) = 0
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (Matrix.mulVec_injective_of_isUnit P.isUnit).eq_iff' (by simp)

theorem natCard_kernel_change (A : Matrix ι ι R) (P Q : (Matrix ι ι R)ˣ) :
    Nat.card (Kernel ((P : Matrix ι ι R) * A * (Q : Matrix ι ι R))) =
      Nat.card (Kernel A) :=
  Nat.card_congr (changeKernelEquiv A P Q)

section Cardinality

variable [Fintype R] [DecidableEq R]

theorem card_kernel_diagonal (d : ι → R) :
    Fintype.card (Kernel (Matrix.diagonal d)) =
      ∏ i, Fintype.card {x : R // d i * x = 0} := by
  classical
  rw [Fintype.card_congr (diagonalKernelEquiv d), Fintype.card_pi]

theorem card_kernel_change (A : Matrix ι ι R) (P Q : (Matrix ι ι R)ˣ) :
    Fintype.card (Kernel ((P : Matrix ι ι R) * A * (Q : Matrix ι ι R))) =
      Fintype.card (Kernel A) :=
  Fintype.card_congr (changeKernelEquiv A P Q)

theorem card_kernel_diagonal_three (D E : R) :
    Fintype.card (Kernel (Matrix.diagonal ![1, D, E])) =
      Fintype.card {x : R // D * x = 0} *
        Fintype.card {x : R // E * x = 0} := by
  rw [card_kernel_diagonal]
  simp [Fin.prod_univ_succ]
  exact Or.inl rfl

end Cardinality

theorem card_pow_annihilator (B j b : ℕ) [NeZero B] :
    Nat.card {x : ZMod (B ^ j) // (B : ZMod (B ^ j)) ^ b * x = 0} =
      B ^ min b j := by
  rcases le_total b j with h | h
  · simpa only [Nat.min_eq_left h] using zmod_card_pow_mul_eq_zero B j b h
  · simpa only [Nat.cast_pow, Nat.gcd_eq_left (pow_dvd_pow B h),
      Nat.min_eq_right h] using zmod_card_mul_eq_zero (B ^ j) (B ^ b)

theorem card_kernel_diagonal_prime_power (B j b e : ℕ) [NeZero B]
    (hje : j ≤ e) :
    Nat.card (Kernel (Matrix.diagonal
      ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e])) =
        B ^ (j + min b j) := by
  classical
  rw [Nat.card_eq_fintype_card, card_kernel_diagonal_three,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    card_pow_annihilator, card_pow_annihilator,
    Nat.min_eq_right hje, pow_add]
  exact Nat.mul_comm _ _

theorem card_kernel_diagonal_prime_power_density (B j b e : ℕ) [NeZero B]
    (hje : j ≤ e) :
    Nat.card (Kernel (Matrix.diagonal
      ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e])) *
          B ^ (j + (j - b)) = (B ^ j) ^ 3 := by
  rw [card_kernel_diagonal_prime_power B j b e hje, ← pow_add, ← pow_mul]
  congr 1
  omega

theorem card_kernel_prime_power_density (B j b e : ℕ) [NeZero B]
    (hje : j ≤ e) (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)))
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)))ˣ)
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e] *
        (Q : Matrix _ _ _)) :
    Nat.card (Kernel C) * B ^ (j + (j - b)) = (B ^ j) ^ 3 := by
  rw [hC, natCard_kernel_change]
  exact card_kernel_diagonal_prime_power_density B j b e hje

theorem card_kernel_reduction_density (B k j b e : ℕ) [NeZero B]
    (hjk : j ≤ k) (hje : j ≤ e)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
        (Q : Matrix _ _ _)) :
    Nat.card (Kernel (C.map
      (ZMod.castHom (pow_dvd_pow B hjk) (ZMod (B ^ j))))) *
        B ^ (j + (j - b)) = (B ^ j) ^ 3 := by
  let f : ZMod (B ^ k) →+* ZMod (B ^ j) :=
    ZMod.castHom (pow_dvd_pow B hjk) (ZMod (B ^ j))
  have hd : (Matrix.diagonal
      ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e]).map f =
      Matrix.diagonal ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e] := by
    ext i l
    by_cases h : i = l
    · subst l
      fin_cases i <;> simp
    · simp [h]
  apply card_kernel_prime_power_density B j b e hje (C.map f)
    (Units.map f.mapMatrix.toMonoidHom P) (Units.map f.mapMatrix.toMonoidHom Q)
  change C.map f = (P : Matrix _ _ _).map f *
    Matrix.diagonal ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e] *
      (Q : Matrix _ _ _).map f
  simpa only [Matrix.map_mul, hd] using congrArg (fun A => A.map f) hC

end Problem355.DiagonalKernel

end OAI

/-! `OAI.Geometry.HeilbronnTriangle.OrbitRowLattice`. -/

namespace OAI


namespace Problem355.OrbitRowLattice

open Matrix

variable {R : Type*} [CommRing R]

theorem rowImage_mul_left_unit
    (P : Matrix.GeneralLinearGroup (Fin 3) R) (C : Matrix (Fin 3) (Fin 3) R) :
    RowLattice.rowImage ((P : Matrix _ _ _) * C) = RowLattice.rowImage C := by
  ext y
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v ᵥ* (P : Matrix _ _ _), ?_⟩
    change v ᵥ* (P.val * C) = y at hv
    change (v ᵥ* P.val) ᵥ* C = y
    rw [Matrix.vecMul_vecMul]
    exact hv
  · rintro ⟨v, hv⟩
    refine ⟨v ᵥ* ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix _ _ _), ?_⟩
    change (v ᵥ* (P⁻¹).val) ᵥ* (P.val * C) = y
    calc
      (v ᵥ* (P⁻¹).val) ᵥ* (P.val * C) = v ᵥ* C := by
        rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = y := hv

theorem rowImage_eq_of_mem_slOrbit
    {C A : Matrix (Fin 3) (Fin 3) R} (hA : A ∈ Section04Orbit.slOrbit C) :
    RowLattice.rowImage A = RowLattice.rowImage C := by
  obtain ⟨g, rfl⟩ := hA
  exact rowImage_mul_left_unit (Matrix.SpecialLinearGroup.toGL g) C

theorem row_mem_rowImage (C : Matrix (Fin 3) (Fin 3) R) (i : Fin 3) :
    C i ∈ RowLattice.rowImage C := by
  refine ⟨Pi.single i 1, ?_⟩
  ext j
  simp [Matrix.single_vecMul]

theorem row_mem_integerRowLattice_of_reduction_mem_slOrbit
    (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C) (i : Fin 3) :
    A i ∈ RowLattice.integerRowLattice h C := by
  change (fun j => (A i j : ZMod h)) ∈ RowLattice.rowImage C
  rw [← rowImage_eq_of_mem_slOrbit hA]
  exact row_mem_rowImage (A.map (Int.castRingHom (ZMod h))) i

theorem det_eq_of_mem_slOrbit
    {C A : Matrix (Fin 3) (Fin 3) R} (hA : A ∈ Section04Orbit.slOrbit C) :
    A.det = C.det := by
  obtain ⟨g, rfl⟩ := hA
  rw [Matrix.det_mul, g.property, one_mul]

theorem det_cast_eq_of_reduction_mem_slOrbit
    (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C) :
    (A.det : ZMod h) = C.det := by
  have hd := det_eq_of_mem_slOrbit hA
  change (Int.castRingHom (ZMod h)) A.det = C.det
  rw [RingHom.map_det]
  exact hd

theorem small_representative_unique {a b h T : ℤ}
    (hmod : a ≡ b [ZMOD h]) (ha : |a| ≤ T) (hb : |b| ≤ T) (hT : 2 * T < h) :
    a = b := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hab : |b - a| < h := abs_lt.mpr ⟨by omega, by omega⟩
  have hd : h ∣ |b - a| := (dvd_abs h (b - a)).mpr (Int.modEq_iff_dvd.mp hmod)
  have hz : |b - a| = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) hab hd
  exact (sub_eq_zero.mp (abs_eq_zero.mp hz)).symm

theorem small_determinants_unique
    (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h))
    (A B : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C)
    (hB : B.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C)
    {T : ℤ} (ha : |A.det| ≤ T) (hb : |B.det| ≤ T) (hT : 2 * T < h) :
    A.det = B.det := by
  apply small_representative_unique (h := (h : ℤ)) (T := T) _ ha hb hT
  apply (ZMod.intCast_eq_intCast_iff _ _ h).mp
  exact (det_cast_eq_of_reduction_mem_slOrbit h C A hA).trans
    (det_cast_eq_of_reduction_mem_slOrbit h C B hB).symm

end Problem355.OrbitRowLattice

end OAI

#print axioms OAI.Problem355.PrimePowerData.nonempty_of_unit
#print axioms OAI.Problem355.PrimePowerData.row_lattice_index
#print axioms OAI.Problem355.PrimePowerData.orbit_lower_bound
#print axioms OAI.Problem355.PrimePowerData.minors_vanish_iff


