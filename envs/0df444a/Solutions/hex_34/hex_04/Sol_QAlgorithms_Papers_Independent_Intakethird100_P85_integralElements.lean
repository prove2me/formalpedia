-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P85.integralElements
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:23:36.194869+00:00
-- url     : https://prove2.me/submissions/6c8f1882-ea82-4365-bd42-e6459449bfa6

import Definitions.hex_d2.hex_ff.Def_QAlgorithms_Papers_Independent_Intakethird100_P85
noncomputable section

namespace IntegralOmegaProof

open QAlgorithms.Papers.Independent.Gap48.P10

open scoped Classical BigOperators

local notation "ω" => QAlgorithms.gateT true true

lemma s2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma s2mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

lemma omega_eq : Complex.exp (Complex.I * Real.pi / 4) =
    ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ := by
  have : Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  apply Complex.ext <;> simp

lemma om_eq : QAlgorithms.gateT true true = ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ := by
  simp [QAlgorithms.gateT, omega_eq]

lemma om2 : (ω) ^ 2 = Complex.I := by
  rw [om_eq]; apply Complex.ext <;> simp [pow_two, s2mul] <;> ring_nf <;> rw [s2sq] <;> norm_num

lemma om4 : (ω) ^ 4 = -1 := by
  rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, om2, Complex.I_sq]

def mulc (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0,
    a 1 * b 3 + a 2 * b 2 + a 3 * b 1 - a 0 * b 0,
    a 2 * b 3 + a 3 * b 2 - a 0 * b 1 - a 1 * b 0,
    a 3 * b 3 - a 0 * b 2 - a 1 * b 1 - a 2 * b 0]

lemma ocv_add (a b : Fin 4 → ℤ) :
    omegaCoordinatesValue a + omegaCoordinatesValue b = omegaCoordinatesValue (a + b) := by
  simp [omegaCoordinatesValue]; ring

lemma ocv_mul (a b : Fin 4 → ℤ) :
    omegaCoordinatesValue a * omegaCoordinatesValue b = omegaCoordinatesValue (mulc a b) := by
  simp only [omegaCoordinatesValue, mulc]
  simp
  linear_combination ((a 0 : ℂ) * b 0 * (ω) ^ 2 + ((a 0 : ℂ) * b 1 + a 1 * b 0) * (ω) +
    ((a 0 : ℂ) * b 2 + a 1 * b 1 + a 2 * b 0)) * om4

lemma Zw_add {x y : ℂ} (hx : InZomega x) (hy : InZomega y) : InZomega (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, (ocv_add a b).symm⟩

lemma Zw_mul {x y : ℂ} (hx : InZomega x) (hy : InZomega y) : InZomega (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨mulc a b, (ocv_mul a b).symm⟩

def g73p_w : ℂ := QAlgorithms.gateT true true

theorem g73p_ocv (a : Fin 4 → ℤ) : omegaCoordinatesValue a =
    (a 0 : ℂ) * g73p_w ^ 3 + (a 1 : ℂ) * g73p_w ^ 2 + (a 2 : ℂ) * g73p_w + (a 3 : ℂ) := rfl

theorem g73p_zint (n : ℤ) : InZomega (n : ℂ) := ⟨![0, 0, 0, n], by
  simp [g73p_ocv]⟩

theorem g73p_zw : InZomega g73p_w := ⟨![0, 0, 1, 0], by simp [g73p_ocv]⟩

end IntegralOmegaProof

end

open IntegralOmegaProof

open QAlgorithms.Papers.Independent.Gap48.P10 (omegaCoordinatesValue)
noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P85

open scoped Classical BigOperators

open QAlgorithms

open QAlgorithms.Papers.Independent.Gap48.P10
  (InZomega InDomega Residue bits residue residueMultiply Reducible)

open QAlgorithms.Papers.Independent.Support21.P13
  (synthesisRing integralRing coordinateValue HTLetter htWordMatrix EntriesInRing cliffordTLibrary)

local notation "omega" => QAlgorithms.gateT true true

local notation "sqrtTwo" => ((Real.sqrt 2 : ℝ) : ℂ)

/-- Remark 2, PDF p.2: Z[omega] consists precisely of the algebraic integers in D[omega]. -/
theorem _root_.solution (z : ℂ) :
    InZomega z ↔ InDomega z ∧ IsIntegral ℤ z := by
  have hp : IsPrimitiveRoot omega 8 := by
    have he : omega = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (8 : ℕ)) := by
      simp [QAlgorithms.gateT]; congr 1 <;> ring
    rw [he]; exact Complex.isPrimitiveRoot_exp 8 (by decide)
  constructor
  · intro hz
    refine ⟨⟨0,by simpa using hz⟩, ?_⟩
    obtain ⟨a,rfl⟩ := hz
    have hi := hp.isIntegral (by decide : 0 < 8)
    unfold omegaCoordinatesValue
    exact (((isIntegral_intCast (R := ℤ) (a 0)).mul (hi.pow 3)).add ((isIntegral_intCast (R := ℤ) (a 1)).mul (hi.pow 2)) |>.add ((isIntegral_intCast (R := ℤ) (a 2)).mul hi)).add (isIntegral_intCast (R := ℤ) _)
  · rintro ⟨⟨k,a,ha⟩,hz⟩
    let K := IntermediateField.adjoin ℚ ({omega} : Set ℂ)
    have hw : omega ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
    have hval : omegaCoordinatesValue a ∈ K := by
      unfold omegaCoordinatesValue
      exact add_mem (add_mem (add_mem (mul_mem (intCast_mem K _) (pow_mem hw 3)) (mul_mem (intCast_mem K _) (pow_mem hw 2))) (mul_mem (intCast_mem K _) hw)) (intCast_mem K _)
    have he : z = omegaCoordinatesValue a / (2 : ℂ)^k := (eq_div_iff (pow_ne_zero k (by norm_num))).2 (by rw [ha,mul_comm])
    have hzK : z ∈ K := he ▸ div_mem hval (pow_mem (natCast_mem K 2) k)
    let v : K := ⟨z,hzK⟩
    let u : K := ⟨omega,hw⟩
    have hu : IsPrimitiveRoot u 8 := IsPrimitiveRoot.of_map_of_injective (f := K.val) hp Subtype.val_injective
    letI : IsCyclotomicExtension {8} ℚ K := (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin 8 ℚ ℂ K hp).2 rfl
    have hv : IsIntegral ℤ v := (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ K ℂ) (algebraMap K ℂ).injective).mp hz
    obtain ⟨y,hy⟩ := (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hu).isIntegral_iff.mp hv
    have hmem : v ∈ Algebra.adjoin ℤ ({u} : Set K) := hy ▸ y.property
    change InZomega (v : ℂ)
    apply Algebra.adjoin_induction (R := ℤ) (A := K) (s := ({u} : Set K)) (p := fun (x : K) _ => InZomega (x : ℂ)) (hx := hmem)
    · intro x hx; obtain rfl := Set.mem_singleton_iff.mp hx; exact g73p_zw
    · intro n; exact g73p_zint n
    · intro x y hx hy h1 h2; exact Zw_add h1 h2
    · intro x y hx hy h1 h2; exact Zw_mul h1 h2

end QAlgorithms.Papers.Independent.Intakethird100.P85

end
