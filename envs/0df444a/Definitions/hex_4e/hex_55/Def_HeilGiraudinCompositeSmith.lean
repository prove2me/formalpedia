-- Prove2me | Definitions.hex_4e.hex_55.Def_HeilGiraudinCompositeSmith
-- name    : HeilGiraudinCompositeSmith
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:11:19.760895+00:00
-- url     : https://prove2.me/theorems/4e55b00a-4fc5-5a36-8e06-441c71c5d5d4
-- title:
--   Heilbronn Giraudin module GiraudinCompositeSmith
-- statement:
--   Module `GiraudinCompositeSmith` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinCompositeSmith.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_ac.hex_17.Def_HeilGiraudinBadLifts
import Definitions.hex_0c.hex_81.Def_HeilGiraudinCompositeOrbit
import Definitions.hex_4b.hex_19.Def_HeilGiraudinPrimeSmith

namespace Heilbronn.Giraudin

noncomputable section

open OrbitSampling OAI.Problem355

/-- Transposition identifies column-tuple orbits with the corresponding left matrix orbit. -/
def transposeOrbitEquiv {h : ℕ} (C : Cols h) :
    MulAction.orbit (MainGroup h) C ≃ Section04Orbit.slOrbit (Matrix.transpose C) := by
  let T : Cols h ≃ Matrix (Fin 3) (Fin 3) (ZMod h) :=
    ⟨Matrix.transpose, Matrix.transpose, Matrix.transpose_transpose, Matrix.transpose_transpose⟩
  apply T.subtypeEquiv
  intro A
  change A ∈ MulAction.orbit (MainGroup h) C ↔
    Matrix.transpose A ∈ Section04Orbit.slOrbit (Matrix.transpose C)
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨G, (sl_action_transpose h G C).symm.trans (congrArg Matrix.transpose hG)⟩
  · rintro ⟨G, hG⟩
    refine ⟨G, T.injective ?_⟩
    exact (sl_action_transpose h G C).trans hG

/-- Product of the two prime-power estimates is the orbit-size assertion in Lemma 3.2. -/
theorem composite_smith_orbit_lower_bound {r q k l : ℕ}
    (hr : r.Prime) (hq : q.Prime) (hk : 0 < k) (hl : 0 < l)
    (hc : (r ^ k).Coprime (q ^ l)) (C : Cols (r ^ k * q ^ l))
    (a : PrimePowerData r k (Matrix.transpose (projectCols (crtLeft hc) C)))
    (b : PrimePowerData q l (Matrix.transpose (projectCols (crtRight hc) C))) :
    letI : NeZero (r ^ k * q ^ l) := ⟨mul_ne_zero (pow_ne_zero _ hr.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
    ((21 / 64 : ℝ) ^ 2 * ((r ^ k * q ^ l : ℕ) : ℝ) ^ 8) /
        (((r ^ a.b * q ^ b.b : ℕ) : ℝ) ^ 3 * ((r ^ a.e * q ^ b.e : ℕ) : ℝ) ^ 2) ≤
      ((orbitFinset (MainGroup (r ^ k * q ^ l)) C).card : ℝ) := by
  let : NeZero (r ^ k) := ⟨pow_ne_zero _ hr.ne_zero⟩
  let : NeZero (q ^ l) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have h₁ := a.orbit_lower_bound hr hk
  have h₂ := b.orbit_lower_bound hq hl
  rw [← Nat.card_congr (transposeOrbitEquiv (projectCols (crtLeft hc) C)), ← card_orbitFinset] at h₁
  rw [← Nat.card_congr (transposeOrbitEquiv (projectCols (crtRight hc) C)), ← card_orbitFinset] at h₂
  rw [card_crt_orbit hc]
  simp only [Nat.cast_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul h₁ h₂ (by positivity) (by positivity))
  push_cast
  rw [← mul_div_mul_comm]
  congr 1 <;> ring

/-- The paper's main modulus is the product of its two specified prime powers. -/
lemma giraudin_main_modulus_factor (r q : ℕ) :
    giraudinMainModulus r q = r ^ 1260 * q ^ 1259 := by
  rw [giraudinMainModulus, mul_pow, ← mul_assoc, ← pow_succ']

/-- Reduction of integer-sample columns at an arbitrary modulus. -/
def matrixColumnResidues (h : ℕ) (A : Matrix (Fin 3) (Fin 3) ℤ) : Cols h :=
  fun j i => (A i j : ZMod h)

lemma projectCols_matrixColumnResidues {a b : ℕ} (f : ZMod a →+* ZMod b)
    (A : Matrix (Fin 3) (Fin 3) ℤ) :
    projectCols f (matrixColumnResidues a A) = matrixColumnResidues b A := by
  funext j i
  exact map_intCast f _

lemma matrixColumnResidues_orbit_card_congr {m n : ℕ} [NeZero m] [NeZero n]
    (h : m = n) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    (orbitFinset (MainGroup m) (matrixColumnResidues m A)).card =
      (orbitFinset (MainGroup n) (matrixColumnResidues n A)).card := by
  subst n
  rfl

lemma giraudinResidueMatrix_pivot_eq {r M q : ℕ} [Fact r.Prime]
    (x : Fin 3 → GaloisField r 3) (B : ℤ) (first : Fin 1260 → Fin M)
    (rest rest' : Fin 2 → Fin 1260 → Fin M) :
    giraudinResidueMatrix (q := q) x B first rest 0 0 =
      giraudinResidueMatrix (q := q) x B first rest' 0 0 := by
  simp only [giraudinResidueMatrix_apply, giraudinSampleDigits, show (0 : Fin 3) ≠ 2 by decide,
    ite_false]

/-- Prime-power Smith data actually exist for both reductions of the sample. -/
theorem giraudin_prime_power_sample_data {r B₂ M : ℕ} [Fact r.Prime] [Fact B₂.Prime]
    (hrB : r < B₂) (hM : 0 < M) (x : Fin 3 → GaloisField r 3) (hx : x 0 ≠ 0)
    (u : Fin 3 → Fin 1260 → Fin M) :
    let A := giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u
    Nonempty (PrimePowerData r 1260 (Matrix.transpose (matrixColumnResidues (r ^ 1260) A))) ∧
    Nonempty (PrimePowerData B₂ 1259 (Matrix.transpose (matrixColumnResidues (B₂ ^ 1259) A))) := by
  intro A
  constructor
  · apply PrimePowerData.nonempty_of_unit (Fact.out : r.Prime)
    change IsUnit (giraudinResidueMatrix (q := r ^ 1260) x ((r : ℤ) * B₂)
      (u 0) (fun i t => u i.succ t) 0 0)
    rw [giraudinResidueMatrix_pivot_eq _ _ _ _ (fun _ _ => ⟨0, hM⟩)]
    exact giraudin_source_pivot_isUnit x (u 0) 0 hM (by decide) hx
  · apply PrimePowerData.nonempty_of_unit (Fact.out : B₂.Prime)
    change IsUnit (giraudinResidueMatrix (q := B₂ ^ 1259) x ((r : ℤ) * B₂)
      (u 0) (fun i t => u i.succ t) 0 0)
    rw [giraudinResidueMatrix_pivot_eq _ _ _ _ (fun _ _ => ⟨0, hM⟩)]
    exact giraudin_auxiliary_pivot_isUnit x (u 0) hM (by decide) hrB

/-- The smaller Smith exponent is an admissible term of the divisor-sum majorant. -/
lemma smith_b_le_integer_minor_depth {p k cap : ℕ} (hp : p.Prime)
    (A : Matrix (Fin 3) (Fin 3) ℤ) (hcap : k ≤ cap)
    (d : PrimePowerData p k (Matrix.transpose (matrixColumnResidues (p ^ k) A))) :
    d.b ≤ integerMatrixMinorDepth p cap A := by
  apply (integerMatrixMinorDepth_tail_iff p cap d.b A (d.b_le_k.trans hcap)).mp
  intro i j a b hij hab
  have hminor := (d.minors_vanish_iff hp d.b_le_k).mpr le_rfl i j a b
  change (ZMod.castHom (Nat.pow_dvd_pow p d.b_le_k) (ZMod (p ^ d.b)))
      (A i a : ZMod (p ^ k)) *
    (ZMod.castHom (Nat.pow_dvd_pow p d.b_le_k) (ZMod (p ^ d.b)))
      (A j b : ZMod (p ^ k)) =
    (ZMod.castHom (Nat.pow_dvd_pow p d.b_le_k) (ZMod (p ^ d.b)))
      (A i b : ZMod (p ^ k)) *
    (ZMod.castHom (Nat.pow_dvd_pow p d.b_le_k) (ZMod (p ^ d.b)))
      (A j a : ZMod (p ^ k)) at hminor
  simp only [map_intCast] at hminor
  have hm : ((A i a * A j b - A i b * A j a : ℤ) : ZMod (p ^ d.b)) = 0 := by
    push_cast
    exact sub_eq_zero.mpr hminor
  simpa only [Nat.cast_pow] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm

private lemma smith_cast_exponents {p k : ℕ}
    {C C' : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))} (h : C = C') (a : PrimePowerData p k C) :
    (h ▸ a : PrimePowerData p k C').b = a.b ∧ (h ▸ a : PrimePowerData p k C').e = a.e := by
  subst C'
  exact ⟨rfl, rfl⟩

/-- The actual orbit bound, with the `D` and `E` factors from the two Smith forms. -/
theorem giraudin_sample_orbit_lower_bound {r B₂ M : ℕ} [Fact r.Prime] [Fact B₂.Prime]
    [NeZero (giraudinMainModulus r B₂)] (hrB : r < B₂)
    (x : Fin 3 → GaloisField r 3) (u : Fin 3 → Fin 1260 → Fin M)
    (a : PrimePowerData r 1260 (Matrix.transpose (matrixColumnResidues (r ^ 1260)
      (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u))))
    (b : PrimePowerData B₂ 1259 (Matrix.transpose (matrixColumnResidues (B₂ ^ 1259)
      (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u)))) :
    (21 / 64 : ℝ)^2 * (giraudinMainModulus r B₂ : ℝ)^8 /
      (((r ^ a.b * B₂ ^ b.b : ℕ) : ℝ)^3 * ((r ^ a.e * B₂ ^ b.e : ℕ) : ℝ)^2) ≤
      ((orbitFinset (MainGroup (giraudinMainModulus r B₂)) (giraudinSampleResidues B₂ x u)).card : ℝ) := by
  have hr : r.Prime := Fact.out
  have hB : B₂.Prime := Fact.out
  let hc := Nat.coprime_pow_primes 1260 1259 hr hB hrB.ne
  let A := giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u
  let C := matrixColumnResidues (r ^ 1260 * B₂ ^ 1259) A
  have ha : projectCols (crtLeft hc) C = matrixColumnResidues (r ^ 1260) A :=
    projectCols_matrixColumnResidues _ A
  have hb : projectCols (crtRight hc) C = matrixColumnResidues (B₂ ^ 1259) A :=
    projectCols_matrixColumnResidues _ A
  let a' : PrimePowerData r 1260 (Matrix.transpose (projectCols (crtLeft hc) C)) :=
    (congrArg Matrix.transpose ha).symm ▸ a
  let b' : PrimePowerData B₂ 1259 (Matrix.transpose (projectCols (crtRight hc) C)) :=
    (congrArg Matrix.transpose hb).symm ▸ b
  have h₁ : a'.b = a.b ∧ a'.e = a.e := smith_cast_exponents (congrArg Matrix.transpose ha).symm a
  have h₂ : b'.b = b.b ∧ b'.e = b.e := smith_cast_exponents (congrArg Matrix.transpose hb).symm b
  have h := composite_smith_orbit_lower_bound hr hB (by decide) (by decide) hc C a' b'
  rw [h₁.1, h₁.2, h₂.1, h₂.2] at h
  let : NeZero (r ^ 1260 * B₂ ^ 1259) := ⟨mul_ne_zero (pow_ne_zero _ hr.ne_zero) (pow_ne_zero _ hB.ne_zero)⟩
  have hcard := matrixColumnResidues_orbit_card_congr (giraudin_main_modulus_factor r B₂) A
  change (21 / 64 : ℝ)^2 * (giraudinMainModulus r B₂ : ℝ)^8 /
      (((r ^ a.b * B₂ ^ b.b : ℕ) : ℝ)^3 * ((r ^ a.e * B₂ ^ b.e : ℕ) : ℝ)^2) ≤
      ((orbitFinset _ (matrixColumnResidues _ A)).card : ℝ)
  rw [hcard]
  have hm : (giraudinMainModulus r B₂ : ℝ) = ((r ^ 1260 * B₂ ^ 1259 : ℕ) : ℝ) :=
    congrArg (fun n : ℕ => (n : ℝ)) (giraudin_main_modulus_factor r B₂)
  rw [hm]
  exact h

/-- The composite Smith divisor `D` is majorized pointwise by the divisor sums
used in the checked Corollary 3.4. -/
theorem giraudin_smith_divisor_le_moment_weight {r B₂ : ℕ} (hr : r.Prime) (hB : B₂.Prime)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (a : PrimePowerData r 1260 (Matrix.transpose (matrixColumnResidues (r ^ 1260) A)))
    (b : PrimePowerData B₂ 1259 (Matrix.transpose (matrixColumnResidues (B₂ ^ 1259) A))) :
    ((r ^ a.b * B₂ ^ b.b : ℕ) : ℝ) ≤
      (∑ i ∈ Finset.range 1261, if i ≤ integerMatrixMinorDepth r 1260 A then (r : ℝ)^i else 0) *
      (∑ j ∈ Finset.range 1260, if j ≤ integerMatrixMinorDepth B₂ 1260 A then (B₂ : ℝ)^j else 0) := by
  have ha := smith_b_le_integer_minor_depth hr A le_rfl a
  have hb := smith_b_le_integer_minor_depth hB A (by decide : 1259 ≤ 1260) b
  simp only [Nat.cast_mul, Nat.cast_pow]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · simpa only [if_pos ha] using
      Finset.single_le_sum (f := fun i => if i ≤ integerMatrixMinorDepth r 1260 A then (r : ℝ)^i else 0)
        (fun i _ => by split_ifs <;> positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le a.b_le_k))
  · simpa only [if_pos hb] using
      Finset.single_le_sum (f := fun j => if j ≤ integerMatrixMinorDepth B₂ 1260 A then (B₂ : ℝ)^j else 0)
        (fun j _ => by split_ifs <;> positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le b.b_le_k))

end
end Heilbronn.Giraudin

#print axioms Heilbronn.Giraudin.composite_smith_orbit_lower_bound
#print axioms Heilbronn.Giraudin.giraudin_prime_power_sample_data
#print axioms Heilbronn.Giraudin.smith_b_le_integer_minor_depth
#print axioms Heilbronn.Giraudin.giraudin_sample_orbit_lower_bound
#print axioms Heilbronn.Giraudin.giraudin_smith_divisor_le_moment_weight


