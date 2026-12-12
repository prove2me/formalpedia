-- Prove2me | solution 1 for ChebyshevFibers.card_chebyshev_trace_fiber
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T12:54:23.064722+00:00
-- url     : https://prove2.me/submissions/9305bc56-d947-49a8-96d1-74a9a38eb2d6

import Mathlib

namespace ChebyshevFibers

open scoped Classical

private theorem pow_range_eq {G : Type*} [CommGroup G] [Finite G] [IsCyclic G] (n : ℕ) :
    (powMonoidHom n : G →* G).range =
      (powMonoidHom (Nat.card G / (Nat.card G).gcd n) : G →* G).ker := by
  let M := Nat.card G
  let d := M.gcd n
  let m := M / d
  have hdM : d ∣ M := Nat.gcd_dvd_left M n
  have hmM : m ∣ M := Nat.div_dvd_of_dvd hdM
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨u, rfl⟩
    change (u ^ n) ^ m = 1
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_right M n
    have hnm : n * m = M * t := by
      calc
        n * m = (d * t) * m := by rw [ht]
        _ = (d * m) * t := by ac_rfl
        _ = M * t := by rw [Nat.mul_div_cancel' hdM]
    rw [← pow_mul, hnm, pow_mul, pow_card_eq_one', one_pow]
  · rw [IsCyclic.card_powMonoidHom_range, IsCyclic.card_powMonoidHom_ker,
      Nat.gcd_eq_right hmM]

/-- A nonempty power fiber in a finite cyclic group has the cardinality of its kernel. -/
private theorem card_pow_fiber {G : Type*} [CommGroup G] [Finite G] [IsCyclic G] (n : ℕ) (z : G) :
    Nat.card {u : G // u ^ n = z} =
      if z ^ (Nat.card G / (Nat.card G).gcd n) = 1 then (Nat.card G).gcd n else 0 := by
  classical
  have hz : (∃ u : G, u ^ n = z) ↔ z ^ (Nat.card G / (Nat.card G).gcd n) = 1 := by
    change z ∈ (powMonoidHom n : G →* G).range ↔
      z ∈ (powMonoidHom (Nat.card G / (Nat.card G).gcd n) : G →* G).ker
    rw [pow_range_eq]
  by_cases h : z ^ (Nat.card G / (Nat.card G).gcd n) = 1
  · rw [if_pos h]
    obtain ⟨u, rfl⟩ := hz.mpr h
    change Nat.card ((powMonoidHom n : G →* G) ⁻¹' {(powMonoidHom n : G →* G) u}) = _
    rw [Nat.card_congr ((powMonoidHom n : G →* G).fiberEquivKer u),
        IsCyclic.card_powMonoidHom_ker]
  · rw [if_neg h]
    let : IsEmpty {u : G // u ^ n = z} := ⟨fun u => h (hz.mp ⟨u, u.property⟩)⟩
    exact Nat.card_of_isEmpty

variable {K : Type*} [Field K] (G : Subgroup Kˣ)

/-- The trace coordinate identifying a unit with its inverse. -/
private def trace (u : G) : K := (u.val : K) + ((u⁻¹ : G).val : K)

/-- The degree-two monic Chebyshev map. -/
private def step (x : K) : K := x ^ 2 - 2

@[simp] private theorem trace_inv (u : G) : trace G u⁻¹ = trace G u := by
  simp [trace, add_comm]

private theorem trace_sq (u : G) : trace G (u ^ 2) = step (trace G u) := by
  simp [trace, step]
  have hu : ((u.val : Kˣ) : K) * ((u.val⁻¹ : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [Units.val_inv_eq_inv_val] at hu
  linear_combination -2 * hu

/-- The iterated trace coordinate follows repeated squaring. -/
private theorem iterate_step_trace (k : ℕ) (u : G) :
    step^[k] (trace G u) = trace G (u ^ (2 ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← trace_sq, pow_succ 2 k, pow_mul]

/-- Each iterate is the monic Chebyshev polynomial of the corresponding power-of-two degree. -/
private theorem iterate_step_eq_chebyshev (k : ℕ) (x : K) :
    step^[k] x = (Polynomial.Chebyshev.C K ((2 ^ k : ℕ) : ℤ)).eval x := by
  induction k with
  | zero => simp [Polynomial.Chebyshev.C_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Nat.cast_mul, Nat.cast_ofNat,
      Polynomial.Chebyshev.C_mul, Polynomial.eval_comp, Polynomial.Chebyshev.C_two]
    simp [step]

/-- The trace has exactly the two possible representatives given by inversion. -/
private theorem trace_eq_iff (u v : G) : trace G u = trace G v ↔ u = v ∨ u = v⁻¹ := by
  constructor
  · intro h
    let a := (u.val : K)
    let b := (v.val : K)
    have ha : a ≠ 0 := (u.val).ne_zero
    have hb : b ≠ 0 := (v.val).ne_zero
    have hinv (w : G) : ((w⁻¹ : G).val : K) = (w.val : K)⁻¹ := by
      simp
    change a + ((u⁻¹ : G).val : K) = b + ((v⁻¹ : G).val : K) at h
    simp only [hinv] at h
    change a + a⁻¹ = b + b⁻¹ at h
    have hfactor : (a - b) * (a * b - 1) = 0 := by
      field_simp [ha, hb] at h
      linear_combination h
    rcases mul_eq_zero.mp hfactor with hab | hab
    · left
      exact Subtype.ext (Units.ext (sub_eq_zero.mp hab))
    · right
      apply Subtype.ext
      apply Units.ext
      change a = ((v⁻¹ : G).val : K)
      rw [hinv]
      change a = b⁻¹
      rw [← one_div]
      exact (eq_div_iff hb).2 (sub_eq_zero.mp hab)
  · rintro (rfl | rfl)
    · rfl
    · simp

/-- Trace-coordinate preimages of a non-ramified target correspond bijectively to the
power fiber of either one of its two group representatives. -/
private noncomputable def chebyshevFiberEquiv (k : ℕ) (z : G) (hz : z ≠ z⁻¹) :
    {u : G // u ^ (2 ^ k) = z} ≃
      {x : K // (∃ u : G, trace G u = x) ∧ step^[k] x = trace G z} := by
  let f : {u : G // u ^ (2 ^ k) = z} →
      {x : K // (∃ u : G, trace G u = x) ∧ step^[k] x = trace G z} :=
    fun u => ⟨trace G u, ⟨u, rfl⟩, by rw [iterate_step_trace, u.property]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro u v huv
    have h := (trace_eq_iff G (u : G) v).mp (congrArg Subtype.val huv)
    rcases h with heq | heq
    · exact Subtype.ext heq
    · exfalso
      apply hz
      calc
        z = (u : G) ^ (2 ^ k) := u.property.symm
        _ = ((v : G)⁻¹) ^ (2 ^ k) := by rw [heq]
        _ = z⁻¹ := by rw [inv_pow, v.property]
  · intro x
    obtain ⟨⟨u, hu⟩, hx⟩ := x.property
    have hu' : trace G (u ^ (2 ^ k)) = trace G z := by
      rwa [← iterate_step_trace, hu]
    rcases (trace_eq_iff G _ _).mp hu' with heq | heq
    · exact ⟨⟨u, heq⟩, Subtype.ext hu⟩
    · refine ⟨⟨u⁻¹, by rw [inv_pow, heq, inv_inv]⟩, Subtype.ext ?_⟩
      simpa [f] using hu

/-- An exact Chebyshev fiber count on the trace of a supplied finite cyclic subgroup. -/
private theorem card_chebyshev_trace_fiber [Finite G] [IsCyclic G] (k : ℕ) (z : G) (hz : z ≠ z⁻¹) :
    Nat.card {x : K // (∃ u : G, trace G u = x) ∧ step^[k] x = trace G z} =
      if z ^ (Nat.card G / (Nat.card G).gcd (2 ^ k)) = 1 then
        (Nat.card G).gcd (2 ^ k) else 0 := by
  classical
  rw [← Nat.card_congr (chebyshevFiberEquiv G k z hz), card_pow_fiber]
  split_ifs <;> rfl

end ChebyshevFibers

open scoped Classical

theorem solution {K : Type*} [Field K] (G : Subgroup Kˣ) [Finite G] [IsCyclic G]
    (k : ℕ) (z : G) (hz : z ≠ z⁻¹) :
    let trace : G → K := fun u => (u.val : K) + ((u⁻¹ : G).val : K)
    let step : K → K := fun x => x ^ 2 - 2
    let d := (Nat.card G).gcd (2 ^ k)
    Nat.card {x : K // (∃ u : G, trace u = x) ∧ step^[k] x = trace z} =
      if z ^ (Nat.card G / d) = 1 then d else 0 := by
  dsimp only
  have h := ChebyshevFibers.card_chebyshev_trace_fiber G k z hz
  unfold ChebyshevFibers.trace ChebyshevFibers.step at h
  rw [h]
