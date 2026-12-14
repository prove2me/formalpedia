-- Prove2me | solution 1 for XiaoAffineDiag.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:39:34.827372+00:00
-- url     : https://prove2.me/submissions/c479de44-6ce6-461f-b768-5f8a0cd59da0

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup

open Matrix

open XiaoAffineDiag

namespace P2M_20b8f249

variable {n : ℕ}

/-! ### Monomial matrices -/

/-- The monomial matrix `|v⟩ ↦ φ v |π v⟩`. -/
def mono (π : Bits n → Bits n) (φ : Bits n → ℂ) : Op n :=
  fun u v => if u = π v then φ v else 0

theorem mono_apply (π : Bits n → Bits n) (φ : Bits n → ℂ) (u v : Bits n) :
    mono π φ u v = if u = π v then φ v else 0 := rfl

theorem mono_mul (π π' : Bits n → Bits n) (φ φ' : Bits n → ℂ) :
    mono π φ * mono π' φ' = mono (fun v => π (π' v)) (fun v => φ (π' v) * φ' v) := by
  ext u v
  rw [Matrix.mul_apply, Finset.sum_eq_single (π' v)]
  · simp only [mono_apply]
    split_ifs <;> simp
  · intro w _ hw
    simp [mono_apply, hw]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem star_mono (π : Bits n → Bits n) (hπ : ∀ v, π (π v) = v) (φ : Bits n → ℂ) :
    star (mono π φ) = mono π (fun v => star (φ (π v))) := by
  ext u v
  rw [Matrix.star_apply, mono_apply, mono_apply]
  by_cases h : u = π v
  · subst h; simp [hπ]
  · have h' : ¬ v = π u := fun h' => h (by rw [h', hπ])
    simp [h, h']

theorem mono_one : mono (fun v : Bits n => v) (fun _ => 1) = 1 := by
  ext u v; simp [mono_apply, Matrix.one_apply]

/-! ### Signs and bit strings -/

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem signOf_zero : signOf 0 = 1 := by simp [signOf]

theorem signOf_add (a b : ZMod 2) : signOf (a + b) = signOf a * signOf b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [signOf] <;> decide

theorem signOf_mul_self (a : ZMod 2) : signOf a * signOf a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [signOf]

theorem norm_signOf (a : ZMod 2) : ‖signOf a‖ = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [signOf]

theorem signOf_pow_four (a : ZMod 2) : signOf a ^ 4 = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> norm_num [signOf]

theorem star_signOf (a : ZMod 2) : star (signOf a) = signOf a := by
  rcases zmod2_cases a with rfl | rfl <;> simp [signOf]

theorem bits_add_self (a : Bits n) : a + a = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (a i) with h | h <;> rw [h] <;> decide

/-! ### Pauli words with an arbitrary complex phase -/

/-- `W c x z = c X(x) Z(z)`. -/
def W (c : ℂ) (x z : Bits n) : Op n := mono (fun v => v + x) (fun v => c * signOf (z ⬝ᵥ v))

theorem W_mul (c c' : ℂ) (x z x' z' : Bits n) :
    W c x z * W c' x' z' = W (c * c' * signOf (z ⬝ᵥ x')) (x + x') (z + z') := by
  unfold W
  rw [mono_mul]
  congr 1
  · funext v; abel
  · funext v; rw [dotProduct_add, add_dotProduct, signOf_add, signOf_add]; ring

theorem W_star (c : ℂ) (x z : Bits n) : star (W c x z) = W (star c * signOf (z ⬝ᵥ x)) x z := by
  unfold W
  rw [star_mono _ (fun v => by rw [add_assoc, bits_add_self, add_zero])]
  congr 1
  funext v
  rw [star_mul', dotProduct_add, signOf_add, star_mul', star_signOf, star_signOf]
  ring

theorem W_zero_zero (c : ℂ) : W c (0 : Bits n) 0 = c • 1 := by
  ext u v
  simp [W, mono_apply, Matrix.one_apply, signOf_zero]

theorem W_one : W (1 : ℂ) (0 : Bits n) 0 = 1 := by
  rw [W_zero_zero, one_smul]

theorem smul_W (a c : ℂ) (x z : Bits n) : a • W c x z = W (a * c) x z := by
  ext u v
  simp only [W, mono_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem xMat_eq_W (a : Bits n) : xMat a = W 1 a 0 := by
  ext u v
  simp [xMat, W, mono_apply, signOf_zero]

theorem zMat_eq_W (z : Bits n) : zMat z = W 1 0 z := by
  ext u v
  simp only [zMat, W, mono_apply, diagonal_apply, add_zero, one_mul]
  split_ifs with h <;> simp_all

theorem pauliMat_eq_W (p : PauliString n) :
    pauliMat p = W (Complex.I ^ p.phase.val) p.x p.z := by
  rw [pauliMat, xMat_eq_W, zMat_eq_W, W_mul, smul_W]
  simp [signOf_zero]

theorem W_diag (c : ℂ) (z : Bits n) : W c 0 z = mono (fun v => v) (fun v => c * signOf (z ⬝ᵥ v)) := by
  unfold W; simp

/-! ### Unitary-group level -/

theorem xMat_mul_self (a : Bits n) : xMat a * xMat a = 1 := by
  rw [xMat_eq_W, W_mul, bits_add_self]
  simp [signOf_zero, W_one]

theorem star_xMat (a : Bits n) : star (xMat a) = xMat a := by
  rw [xMat_eq_W, W_star]; simp [signOf_zero]

/-- `X(a)` as an element of the unitary group. -/
def X (a : Bits n) : UG n :=
  ⟨xMat a, by rw [Matrix.mem_unitaryGroup_iff, star_xMat, xMat_mul_self]⟩

@[simp] theorem X_val (a : Bits n) : ((X a : UG n) : Op n) = xMat a := rfl

theorem X_mul (a b : Bits n) : X a * X b = X (a + b) := by
  apply Subtype.ext
  rw [Matrix.UnitaryGroup.mul_val, X_val, X_val, X_val, xMat_eq_W, xMat_eq_W, xMat_eq_W, W_mul]
  simp [signOf_zero]

theorem X_mul_self (a : Bits n) : X a * X a = 1 := by
  apply Subtype.ext
  rw [Matrix.UnitaryGroup.mul_val, X_val, xMat_mul_self, Matrix.UnitaryGroup.one_val]

theorem X_inv (a : Bits n) : (X a)⁻¹ = X a := inv_eq_of_mul_eq_one_right (X_mul_self a)

theorem X_comm (a b : Bits n) : X a * X b = X b * X a := by
  rw [X_mul, X_mul, add_comm]

/-- Diagonal unitaries. -/
def IsD (U : UG n) : Prop := ∃ φ : Bits n → ℂ, (U : Op n) = mono (fun v => v) φ

theorem isDiagU_iff (U : UG n) : IsDiagU U ↔ IsD U := by
  constructor
  · intro h
    refine ⟨fun u => (U : Op n) u u, ?_⟩
    ext u v
    rw [mono_apply]
    by_cases huv : u = v
    · subst huv; simp
    · rw [if_neg huv]; exact h u v huv
  · rintro ⟨φ, hφ⟩ u v huv
    rw [hφ, mono_apply, if_neg huv]

theorem IsD.mul {U V : UG n} (hU : IsD U) (hV : IsD V) : IsD (U * V) := by
  obtain ⟨φ, hφ⟩ := hU
  obtain ⟨ψ, hψ⟩ := hV
  exact ⟨fun v => φ v * ψ v, by rw [Matrix.UnitaryGroup.mul_val, hφ, hψ, mono_mul]⟩

theorem IsD.inv {U : UG n} (hU : IsD U) : IsD U⁻¹ := by
  obtain ⟨φ, hφ⟩ := hU
  exact ⟨fun v => star (φ v), by rw [Matrix.UnitaryGroup.inv_val, hφ, star_mono _ (fun v => rfl)]⟩

theorem IsD.comm {U V : UG n} (hU : IsD U) (hV : IsD V) : U * V = V * U := by
  obtain ⟨φ, hφ⟩ := hU
  obtain ⟨ψ, hψ⟩ := hV
  apply Subtype.ext
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, hφ, hψ, mono_mul, mono_mul]
  congr 1
  funext v; ring

theorem xMat_eq_mono (a : Bits n) : xMat a = mono (fun v => v + a) (fun _ => 1) := rfl

theorem IsD.X_conj {U : UG n} (hU : IsD U) (a : Bits n) : IsD (X a * U * X a) := by
  obtain ⟨φ, hφ⟩ := hU
  refine ⟨fun v => φ (v + a), ?_⟩
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, X_val, hφ, xMat_eq_mono,
    mono_mul, mono_mul]
  congr 1
  · funext v; rw [add_assoc, bits_add_self, add_zero]
  · funext v; ring

/-! ### Pauli predicates -/

theorem fourth_roots {c : ℂ} (hc : c ^ 4 = 1) :
    c = 1 ∨ c = Complex.I ∨ c = -1 ∨ c = -Complex.I := by
  have h : (c - 1) * (c - Complex.I) * (c + 1) * (c + Complex.I) = 0 := by
    linear_combination (1 - c ^ 2) * Complex.I_sq + hc
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · left; linear_combination h
      · right; left; linear_combination h
    · right; right; left; linear_combination h
  · right; right; right; linear_combination h

theorem pauliGroup_iff (U : UG n) :
    U ∈ pauliGroup n ↔ ∃ c x z, c ^ 4 = 1 ∧ (U : Op n) = W c x z := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨Complex.I ^ p.phase.val, p.x, p.z, ?_, by rw [hp, pauliMat_eq_W]⟩
    rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]
  · rintro ⟨c, x, z, hc, hU⟩
    rcases fourth_roots hc with h | h | h | h
    · exact ⟨⟨0, x, z⟩, by rw [hU, pauliMat_eq_W, h]; simp⟩
    · refine ⟨⟨1, x, z⟩, ?_⟩
      rw [hU, pauliMat_eq_W, h]
      have : (1 : ZMod 4).val = 1 := rfl
      simp [this]
    · refine ⟨⟨2, x, z⟩, ?_⟩
      rw [hU, pauliMat_eq_W, h]
      have : (2 : ZMod 4).val = 2 := rfl
      simp [this]
    · refine ⟨⟨3, x, z⟩, ?_⟩
      rw [hU, pauliMat_eq_W, h]
      have : (3 : ZMod 4).val = 3 := rfl
      simp [this, pow_succ]

theorem phasePauli_iff (U : UG n) :
    U ∈ phasePauli n ↔ ∃ c x z, ‖c‖ = 1 ∧ (U : Op n) = W c x z := by
  constructor
  · rintro ⟨ϕ, p, hp⟩
    refine ⟨Complex.exp (ϕ * Complex.I) * Complex.I ^ p.phase.val, p.x, p.z, ?_, ?_⟩
    · rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, one_pow, one_mul]
    · rw [hp, pauliMat_eq_W, smul_W]
  · rintro ⟨c, x, z, hc, hU⟩
    have h1 : Complex.exp (↑(Complex.arg c) * Complex.I) = c := by
      have := Complex.norm_mul_exp_arg_mul_I c
      rwa [hc, Complex.ofReal_one, one_mul] at this
    refine ⟨Complex.arg c, ⟨0, x, z⟩, ?_⟩
    rw [hU, pauliMat_eq_W, smul_W]
    congr 1
    simp only [ZMod.val_zero, pow_zero, mul_one]
    rw [h1]

theorem globalPhases_iff (U : UG n) :
    U ∈ globalPhases n ↔ ∃ c, ‖c‖ = 1 ∧ (U : Op n) = W c 0 0 := by
  constructor
  · rintro ⟨ϕ, hp⟩
    exact ⟨Complex.exp (ϕ * Complex.I), Complex.norm_exp_ofReal_mul_I ϕ, by rw [hp, W_zero_zero]⟩
  · rintro ⟨c, hc, hU⟩
    have h1 : Complex.exp (↑(Complex.arg c) * Complex.I) = c := by
      have := Complex.norm_mul_exp_arg_mul_I c
      rwa [hc, Complex.ofReal_one, one_mul] at this
    refine ⟨Complex.arg c, ?_⟩
    rw [hU, W_zero_zero, h1]

theorem norm_of_pow_four {c : ℂ} (hc : c ^ 4 = 1) : ‖c‖ = 1 := by
  have : ‖c‖ ^ 4 = 1 := by rw [← norm_pow, hc, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) (by norm_num)).1 this

theorem mul_star_of_norm {c : ℂ} (hc : ‖c‖ = 1) : c * star c = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num

theorem pa_ph {U : UG n} (h : U ∈ pauliGroup n) : U ∈ phasePauli n := by
  rw [pauliGroup_iff] at h
  rw [phasePauli_iff]
  obtain ⟨c, x, z, hc, hU⟩ := h
  exact ⟨c, x, z, norm_of_pow_four hc, hU⟩

theorem ph_mul {U V : UG n} (hU : U ∈ phasePauli n) (hV : V ∈ phasePauli n) :
    U * V ∈ phasePauli n := by
  rw [phasePauli_iff] at *
  obtain ⟨c, x, z, hc, hU⟩ := hU
  obtain ⟨c', x', z', hc', hV⟩ := hV
  refine ⟨c * c' * signOf (z ⬝ᵥ x'), x + x', z + z', ?_, ?_⟩
  · rw [norm_mul, norm_mul, hc, hc', norm_signOf]; norm_num
  · rw [Matrix.UnitaryGroup.mul_val, hU, hV, W_mul]

theorem ph_inv {U : UG n} (hU : U ∈ phasePauli n) : U⁻¹ ∈ phasePauli n := by
  rw [phasePauli_iff] at *
  obtain ⟨c, x, z, hc, hU⟩ := hU
  refine ⟨star c * signOf (z ⬝ᵥ x), x, z, ?_, ?_⟩
  · rw [norm_mul, norm_star, hc, norm_signOf]; norm_num
  · rw [Matrix.UnitaryGroup.inv_val, hU, W_star]

theorem ph_conj_pa {U e : UG n} (hU : U ∈ phasePauli n) (he : e ∈ pauliGroup n) :
    U * e * U⁻¹ ∈ pauliGroup n := by
  rw [phasePauli_iff] at hU
  rw [pauliGroup_iff] at *
  obtain ⟨c, x, z, hc, hU⟩ := hU
  obtain ⟨c', x', z', hc', he⟩ := he
  refine ⟨c' * signOf (z ⬝ᵥ x') * signOf (z' ⬝ᵥ x), x', z', ?_, ?_⟩
  · rw [mul_pow, mul_pow, hc', signOf_pow_four, signOf_pow_four]; norm_num
  · rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val,
      hU, he, W_star, W_mul, W_mul]
    have hx : x + x' + x = x' := by
      rw [add_comm x x', add_assoc, bits_add_self, add_zero]
    have hz : z + z' + z = z' := by
      rw [add_comm z z', add_assoc, bits_add_self, add_zero]
    rw [hx, hz]
    congr 1
    rw [add_dotProduct, signOf_add]
    have hcc := mul_star_of_norm hc
    have hs := signOf_mul_self (z ⬝ᵥ x)
    linear_combination (c' * signOf (z ⬝ᵥ x') * signOf (z ⬝ᵥ x) * signOf (z ⬝ᵥ x) *
      signOf (z' ⬝ᵥ x)) * hcc + (c' * signOf (z ⬝ᵥ x') * signOf (z' ⬝ᵥ x)) * hs

theorem X_pa (a : Bits n) : X a ∈ pauliGroup n := by
  rw [pauliGroup_iff]
  exact ⟨1, a, 0, one_pow _, by rw [X_val, xMat_eq_W]⟩

theorem gp_mul {U V : UG n} (hU : U ∈ globalPhases n) (hV : V ∈ globalPhases n) :
    U * V ∈ globalPhases n := by
  rw [globalPhases_iff] at *
  obtain ⟨c, hc, hU⟩ := hU
  obtain ⟨c', hc', hV⟩ := hV
  refine ⟨c * c', by rw [norm_mul, hc, hc', one_mul], ?_⟩
  rw [Matrix.UnitaryGroup.mul_val, hU, hV, W_mul]
  simp [signOf_zero]

theorem gp_inv {U : UG n} (hU : U ∈ globalPhases n) : U⁻¹ ∈ globalPhases n := by
  rw [globalPhases_iff] at *
  obtain ⟨c, hc, hU⟩ := hU
  refine ⟨star c, by rw [norm_star, hc], ?_⟩
  rw [Matrix.UnitaryGroup.inv_val, hU, W_star]
  simp [signOf_zero]

/-! ### The hierarchy -/

theorem mem_C_succ_succ (k : ℕ) (U : UG n) :
    U ∈ cliffordLevel n (k + 2) ↔ ∀ e ∈ pauliGroup n, U * e * U⁻¹ ∈ cliffordLevel n (k + 1) :=
  Iff.rfl

theorem C_mul_pa : ∀ k : ℕ, ∀ U ∈ cliffordLevel n (k + 1), ∀ e ∈ pauliGroup n,
    U * e ∈ cliffordLevel n (k + 1)
  | 0 => fun _ hU _ he => ph_mul hU (pa_ph he)
  | k + 1 => by
    intro U hU e he
    rw [mem_C_succ_succ] at hU ⊢
    intro e' he'
    have h1 : U * e * e' * (U * e)⁻¹ = U * (e * e' * e⁻¹) * U⁻¹ := by group
    rw [h1]
    exact hU _ (ph_conj_pa (pa_ph he) he')

theorem ph_C : ∀ k : ℕ, ∀ U ∈ phasePauli n, U ∈ cliffordLevel n (k + 1)
  | 0 => fun _ hU => hU
  | k + 1 => fun U hU => (mem_C_succ_succ k U).2 fun _ he => ph_C k _ (pa_ph (ph_conj_pa hU he))

theorem conj_C (G : UG n) (h1 : ∀ e ∈ pauliGroup n, G⁻¹ * e * G ∈ pauliGroup n)
    (h2 : ∀ U ∈ phasePauli n, G * U * G⁻¹ ∈ phasePauli n) :
    ∀ k : ℕ, ∀ U ∈ cliffordLevel n (k + 1), G * U * G⁻¹ ∈ cliffordLevel n (k + 1)
  | 0 => h2
  | k + 1 => fun U hU => (mem_C_succ_succ k _).2 fun e he => by
      have : G * U * G⁻¹ * e * (G * U * G⁻¹)⁻¹ = G * (U * (G⁻¹ * e * G) * U⁻¹) * G⁻¹ := by group
      rw [this]
      exact conj_C G h1 h2 k _ ((mem_C_succ_succ k U).1 hU _ (h1 e he))

/-- `δ_a(D) = D X(a) D⁻¹ X(a)`. -/
def dl (a : Bits n) (D : UG n) : UG n := D * X a * D⁻¹ * X a

theorem dl_eq (a : Bits n) (D : UG n) : dl a D = D * (X a * D⁻¹ * X a) := by
  unfold dl; group

theorem IsD.dl {D : UG n} (hD : IsD D) (a : Bits n) : IsD (dl a D) := by
  rw [dl_eq]
  exact hD.mul (hD.inv.X_conj a)

theorem dl_mul {D D' : UG n} (hD : IsD D) (hD' : IsD D') (a : Bits n) :
    dl a (D * D') = dl a D * dl a D' := by
  have e1 : dl a (D * D') = D * dl a D' * (X a * D⁻¹ * X a) := by
    unfold dl
    rw [show D * (D' * X a * D'⁻¹ * X a) * (X a * D⁻¹ * X a) =
        D * D' * X a * D'⁻¹ * (X a * X a) * D⁻¹ * X a by group, X_mul_self]
    group
  rw [e1, hD.comm (hD'.dl a), mul_assoc, ← dl_eq, (hD'.dl a).comm (hD.dl a)]

theorem dl_inv {D : UG n} (hD : IsD D) (a : Bits n) : dl a D⁻¹ = (dl a D)⁻¹ := by
  have h := (hD.X_conj a).comm hD.inv
  unfold dl
  simp only [_root_.mul_inv_rev, inv_inv, X_inv]
  calc D⁻¹ * X a * D * X a = D⁻¹ * (X a * D * X a) := by group
    _ = X a * D * X a * D⁻¹ := h.symm
    _ = X a * (D * (X a * D⁻¹)) := by group

theorem conj_formula {D e : UG n} (hD : IsD D) (a : Bits n) (hZ : IsD (X a * e)) :
    D * e * D⁻¹ = dl a D * e := by
  have h1 : (X a * e) * D⁻¹ = D⁻¹ * (X a * e) := hZ.comm hD.inv
  unfold dl
  calc D * e * D⁻¹ = D * (X a * X a) * e * D⁻¹ := by rw [X_mul_self, mul_one]
    _ = D * X a * ((X a * e) * D⁻¹) := by group
    _ = D * X a * (D⁻¹ * (X a * e)) := by rw [h1]
    _ = D * X a * D⁻¹ * X a * e := by group

theorem pa_split {e : UG n} (he : e ∈ pauliGroup n) : ∃ a, IsD (X a * e) := by
  rw [pauliGroup_iff] at he
  obtain ⟨c, a, z, -, he⟩ := he
  refine ⟨a, fun v => c * signOf (z ⬝ᵥ v), ?_⟩
  rw [Matrix.UnitaryGroup.mul_val, X_val, he, xMat_eq_W, W_mul, bits_add_self, ← W_diag]
  simp [signOf_zero]

theorem pa_split' {e : UG n} (he : e ∈ pauliGroup n) : ∃ a, IsD (e * X a) := by
  rw [pauliGroup_iff] at he
  obtain ⟨c, a, z, -, he⟩ := he
  refine ⟨a, fun v => (c * signOf (z ⬝ᵥ a)) * signOf (z ⬝ᵥ v), ?_⟩
  rw [Matrix.UnitaryGroup.mul_val, X_val, he, xMat_eq_W, W_mul, bits_add_self, ← W_diag]
  simp

theorem key : ∀ k : ℕ, ∀ D ∈ diagLevel n (k + 1), ∀ a : Bits n, dl a D ∈ diagLevel n k
  | 0 => by
    rintro D ⟨hD, hDd⟩ a
    refine ⟨?_, (isDiagU_iff _).2 (((isDiagU_iff _).1 hDd).dl a)⟩
    show dl a D ∈ globalPhases n
    rw [globalPhases_iff]
    have hD' : D ∈ phasePauli n := hD
    rw [phasePauli_iff] at hD'
    obtain ⟨c, x, z, hc, hDm⟩ := hD'
    refine ⟨signOf (z ⬝ᵥ a), norm_signOf _, ?_⟩
    simp only [dl, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val, X_val, hDm, W_star,
      xMat_eq_W, W_mul]
    have hx : x + a + x + a = 0 := by
      rw [show x + a + x + a = (x + x) + (a + a) by abel, bits_add_self, bits_add_self, add_zero]
    have hz : z + 0 + z + 0 = 0 := by
      rw [add_zero, add_zero, bits_add_self]
    rw [hx, hz]
    congr 1
    simp only [add_zero, bits_add_self, zero_dotProduct, signOf_zero, mul_one]
    have hcc := mul_star_of_norm hc
    have hs := signOf_mul_self (z ⬝ᵥ x)
    linear_combination (signOf (z ⬝ᵥ a) * signOf (z ⬝ᵥ x) * signOf (z ⬝ᵥ x)) * hcc +
      signOf (z ⬝ᵥ a) * hs
  | k + 1 => by
    rintro D ⟨hD, hDd⟩ a
    refine ⟨?_, (isDiagU_iff _).2 (((isDiagU_iff _).1 hDd).dl a)⟩
    have h1 : D * X a * D⁻¹ ∈ cliffordLevel n (k + 1) := (mem_C_succ_succ k D).1 hD _ (X_pa a)
    exact C_mul_pa k _ h1 _ (X_pa a)

theorem grp : ∀ k : ℕ, (∀ D ∈ diagLevel n k, ∀ D' ∈ diagLevel n k, D * D' ∈ diagLevel n k) ∧
    (∀ D ∈ diagLevel n k, D⁻¹ ∈ diagLevel n k)
  | 0 => ⟨fun _ hD _ hD' => ⟨gp_mul hD.1 hD'.1, (isDiagU_iff _).2
      (((isDiagU_iff _).1 hD.2).mul ((isDiagU_iff _).1 hD'.2))⟩,
    fun _ hD => ⟨gp_inv hD.1, (isDiagU_iff _).2 ((isDiagU_iff _).1 hD.2).inv⟩⟩
  | 1 => ⟨fun _ hD _ hD' => ⟨ph_mul hD.1 hD'.1, (isDiagU_iff _).2
      (((isDiagU_iff _).1 hD.2).mul ((isDiagU_iff _).1 hD'.2))⟩,
    fun _ hD => ⟨ph_inv hD.1, (isDiagU_iff _).2 ((isDiagU_iff _).1 hD.2).inv⟩⟩
  | k + 2 => by
    have IH := grp (k + 1)
    constructor
    · rintro D ⟨hD, hDd⟩ D' ⟨hD', hDd'⟩
      have hI := (isDiagU_iff _).1 hDd
      have hI' := (isDiagU_iff _).1 hDd'
      refine ⟨(mem_C_succ_succ k _).2 fun e he => ?_, (isDiagU_iff _).2 (hI.mul hI')⟩
      obtain ⟨a, hZ⟩ := pa_split he
      rw [conj_formula (hI.mul hI') a hZ, dl_mul hI hI']
      exact C_mul_pa k _ (IH.1 _ (key (k + 1) D ⟨hD, hDd⟩ a) _ (key (k + 1) D' ⟨hD', hDd'⟩ a)).1
        _ he
    · rintro D ⟨hD, hDd⟩
      have hI := (isDiagU_iff _).1 hDd
      refine ⟨(mem_C_succ_succ k _).2 fun e he => ?_, (isDiagU_iff _).2 hI.inv⟩
      obtain ⟨a, hZ⟩ := pa_split he
      rw [conj_formula hI.inv a hZ, dl_inv hI]
      exact C_mul_pa k _ (IH.2 _ (key (k + 1) D ⟨hD, hDd⟩ a)).1 _ he

/-! ### CNOT -/

theorem cnot_eq_mono (c t : Fin n) :
    cnotGate c t = mono (fun v => v + v c • unitBits t) (fun _ => 1) := rfl

theorem cnot_fc {c t : Fin n} (hct : c ≠ t) (v : Bits n) : (v + v c • unitBits t) c = v c := by
  simp [unitBits, hct]

theorem cnot_ff {c t : Fin n} (hct : c ≠ t) (v : Bits n) :
    (v + v c • unitBits t) + (v + v c • unitBits t) c • unitBits t = v := by
  rw [cnot_fc hct, add_assoc, bits_add_self, add_zero]

theorem cnot_f_add {c t : Fin n} (hct : c ≠ t) (v x : Bits n) :
    (v + v c • unitBits t + x) + (v + v c • unitBits t + x) c • unitBits t =
      v + (x + x c • unitBits t) := by
  have hc : (v + v c • unitBits t + x) c = v c + x c := by
    rw [Pi.add_apply, cnot_fc hct]
  rw [hc, add_smul]
  rw [show v + v c • unitBits t + x + (v c • unitBits t + x c • unitBits t) =
      v + (x + x c • unitBits t) + (v c • unitBits t + v c • unitBits t) by abel, bits_add_self,
    add_zero]

theorem cnot_dot (c t : Fin n) (z v : Bits n) :
    z ⬝ᵥ (v + v c • unitBits t) = (z + z t • unitBits c) ⬝ᵥ v := by
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, unitBits,
    dotProduct_single, single_dotProduct, smul_eq_mul]
  ring

theorem cnot_mul_self {c t : Fin n} (hct : c ≠ t) :
    cnotGate c t * cnotGate c t = (1 : Op n) := by
  rw [cnot_eq_mono, mono_mul, ← mono_one]
  congr 1
  · funext v; exact cnot_ff hct v
  · funext v; ring

theorem cnot_conj_W {c t : Fin n} (hct : c ≠ t) (c' : ℂ) (x z : Bits n) :
    cnotGate c t * W c' x z * cnotGate c t =
      W c' (x + x c • unitBits t) (z + z t • unitBits c) := by
  rw [cnot_eq_mono, W, mono_mul, mono_mul, W]
  congr 1
  · funext v; exact cnot_f_add hct v x
  · funext v; rw [cnot_dot]; ring

theorem cnot_conj_diag {c t : Fin n} (hct : c ≠ t) (φ : Bits n → ℂ) :
    cnotGate c t * mono (fun v => v) φ * cnotGate c t =
      mono (fun v => v) (fun v => φ (v + v c • unitBits t)) := by
  rw [cnot_eq_mono, mono_mul, mono_mul]
  congr 1
  · funext v; exact cnot_ff hct v
  · funext v; ring

section CNOTU

variable {G : UG n} {c t : Fin n} (hct : c ≠ t) (hG : (G : Op n) = cnotGate c t)
include hct hG

theorem cnotU_mul_self : G * G = 1 := by
  apply Subtype.ext
  rw [Matrix.UnitaryGroup.mul_val, hG, cnot_mul_self hct, Matrix.UnitaryGroup.one_val]

theorem cnotU_inv : G⁻¹ = G := inv_eq_of_mul_eq_one_right (cnotU_mul_self hct hG)

theorem cnotU_h1 : ∀ e ∈ pauliGroup n, G⁻¹ * e * G ∈ pauliGroup n := by
  intro e he
  rw [cnotU_inv hct hG]
  rw [pauliGroup_iff] at he ⊢
  obtain ⟨c', x, z, hc', he⟩ := he
  exact ⟨c', _, _, hc', by
    rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, hG, he, cnot_conj_W hct]⟩

theorem cnotU_h2 : ∀ U ∈ phasePauli n, G * U * G⁻¹ ∈ phasePauli n := by
  intro U hU
  rw [cnotU_inv hct hG]
  rw [phasePauli_iff] at hU ⊢
  obtain ⟨c', x, z, hc', hU⟩ := hU
  exact ⟨c', _, _, hc', by
    rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, hG, hU, cnot_conj_W hct]⟩

theorem cnotU_hd : ∀ D : UG n, IsD D → IsD (G * D * G⁻¹) := by
  rintro D ⟨φ, hφ⟩
  rw [cnotU_inv hct hG]
  exact ⟨_, by rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, hG, hφ,
    cnot_conj_diag hct]⟩

theorem cnotU_hx : ∀ a : Bits n, ∃ b, G * X a * G⁻¹ = X b := by
  intro a
  refine ⟨a + a c • unitBits t, ?_⟩
  rw [cnotU_inv hct hG]
  apply Subtype.ext
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, hG, X_val, X_val, xMat_eq_W,
    xMat_eq_W, cnot_conj_W hct]
  simp

end CNOTU

/-! ### Normalizing `XD(k+1)` -/

theorem mem_xd_iff (k : ℕ) (U : UG n) :
    U ∈ xdLevel n k ↔ ∃ D ∈ diagLevel n k, ∃ a, U = D * X a := by
  constructor
  · rintro ⟨D, hD, a, h⟩
    exact ⟨D, hD, a, Subtype.ext (by rw [Matrix.UnitaryGroup.mul_val, X_val, h])⟩
  · rintro ⟨D, hD, a, rfl⟩
    exact ⟨D, hD, a, by rw [Matrix.UnitaryGroup.mul_val, X_val]⟩

theorem norm_gen (k : ℕ) (G : UG n) (h1 : ∀ e ∈ pauliGroup n, G⁻¹ * e * G ∈ pauliGroup n)
    (h2 : ∀ U ∈ phasePauli n, G * U * G⁻¹ ∈ phasePauli n)
    (hd : ∀ D : UG n, IsD D → IsD (G * D * G⁻¹))
    (hx : ∀ a : Bits n, ∃ b, G * X a * G⁻¹ = X b) :
    ∀ E ∈ xdLevel n (k + 1), G * E * G⁻¹ ∈ xdLevel n (k + 1) := by
  intro E hE
  rw [mem_xd_iff] at hE ⊢
  obtain ⟨D, ⟨hD, hDd⟩, a, rfl⟩ := hE
  obtain ⟨b, hb⟩ := hx a
  refine ⟨G * D * G⁻¹, ⟨conj_C G h1 h2 k D hD, (isDiagU_iff _).2 (hd D ((isDiagU_iff _).1 hDd))⟩,
    b, ?_⟩
  rw [← hb]; group

theorem norm_X (k : ℕ) (b : Bits n) :
    ∀ E ∈ xdLevel n (k + 1), X b * E * (X b)⁻¹ ∈ xdLevel n (k + 1) := by
  apply norm_gen k (X b)
  · intro e he
    have := ph_conj_pa (pa_ph (X_pa b)) he
    rw [X_inv] at this ⊢
    exact this
  · intro U hU
    exact ph_mul (ph_mul (pa_ph (X_pa b)) hU) (ph_inv (pa_ph (X_pa b)))
  · intro D hD
    rw [X_inv]; exact hD.X_conj b
  · intro a
    exact ⟨a, by rw [X_inv, X_comm b a, mul_assoc, X_mul_self, mul_one]⟩

theorem norm_cnot (k : ℕ) {G : UG n} {c t : Fin n} (hct : c ≠ t)
    (hG : (G : Op n) = cnotGate c t) :
    ∀ E ∈ xdLevel n (k + 1), G * E * G⁻¹ ∈ xdLevel n (k + 1) :=
  norm_gen k G (cnotU_h1 hct hG) (cnotU_h2 hct hG) (cnotU_hd hct hG) (cnotU_hx hct hG)

theorem norm_diag (k : ℕ) (D₀ : UG n) (hD₀ : D₀ ∈ diagLevel n (k + 2)) :
    ∀ E ∈ xdLevel n (k + 1), D₀ * E * D₀⁻¹ ∈ xdLevel n (k + 1) := by
  intro E hE
  rw [mem_xd_iff] at hE ⊢
  obtain ⟨D, hD, a, rfl⟩ := hE
  have hI₀ := (isDiagU_iff _).1 hD₀.2
  have hI := (isDiagU_iff _).1 hD.2
  refine ⟨D * dl a D₀, (grp (k + 1)).1 _ hD _ (key (k + 1) D₀ hD₀ a), a, ?_⟩
  unfold dl
  rw [show D * (D₀ * X a * D₀⁻¹ * X a) * X a = D * D₀ * X a * D₀⁻¹ * (X a * X a) by group,
    X_mul_self, mul_one, ← hI₀.comm hI]
  group

theorem gen_norm (k : ℕ) (x : UG n) (hx : x ∈ affineGens n ∪ diagLevel n (k + 2)) :
    ∀ E ∈ xdLevel n (k + 1), x * E * x⁻¹ ∈ xdLevel n (k + 1) := by
  rcases hx with (⟨i, hi⟩ | ⟨c, t, hct, hG⟩) | hD
  · have : x = X (unitBits i) := Subtype.ext hi
    subst this
    exact norm_X k _
  · exact norm_cnot k hct hG
  · exact norm_diag k x hD

theorem gen_inv_norm (k : ℕ) (x : UG n) (hx : x ∈ affineGens n ∪ diagLevel n (k + 2)) :
    ∀ E ∈ xdLevel n (k + 1), x⁻¹ * E * x⁻¹⁻¹ ∈ xdLevel n (k + 1) := by
  rcases hx with (⟨i, hi⟩ | ⟨c, t, hct, hG⟩) | hD
  · have : x = X (unitBits i) := Subtype.ext hi
    subst this
    rw [X_inv]; exact norm_X k _
  · rw [cnotU_inv hct hG]; exact norm_cnot k hct hG
  · exact norm_diag k x⁻¹ ((grp (k + 2)).2 x hD)

theorem pa_xd (k : ℕ) {P : UG n} (hP : P ∈ pauliGroup n) : P ∈ xdLevel n (k + 1) := by
  rw [mem_xd_iff]
  obtain ⟨a, hZ⟩ := pa_split' hP
  refine ⟨P * X a, ⟨ph_C k _ (ph_mul (pa_ph hP) (pa_ph (X_pa a))), (isDiagU_iff _).2 hZ⟩, a, ?_⟩
  rw [mul_assoc, X_mul_self, mul_one]

theorem comm_formula {D₁ D₂ : UG n} (h₁ : IsD D₁) (h₂ : IsD D₂) (a b : Bits n) :
    D₁ * X a * (D₂ * X b) * (D₁ * X a)⁻¹ * (D₂ * X b)⁻¹ = dl b D₁ * (dl a D₂)⁻¹ := by
  have hRS := (h₁.inv.X_conj b).comm (h₂.X_conj a)
  unfold dl
  simp only [_root_.mul_inv_rev, inv_inv, X_inv]
  calc _ = D₁ * (X a * D₂ * (X b * X a) * D₁⁻¹ * X b) * D₂⁻¹ := by group
    _ = D₁ * (X a * D₂ * (X a * X b) * D₁⁻¹ * X b) * D₂⁻¹ := by rw [X_comm b a]
    _ = D₁ * ((X a * D₂ * X a) * (X b * D₁⁻¹ * X b)) * D₂⁻¹ := by group
    _ = D₁ * ((X b * D₁⁻¹ * X b) * (X a * D₂ * X a)) * D₂⁻¹ := by rw [hRS]
    _ = _ := by group

end P2M_20b8f249

open P2M_20b8f249 in
theorem solution (n ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    (∀ U ∈ adGroup n ℓ, ∀ P ∈ pauliGroup n, U * P * U⁻¹ ∈ xdLevel n (ℓ - 1)) ∧
    (∀ E₁ ∈ xdLevel n (ℓ - 1), ∀ E₂ ∈ xdLevel n (ℓ - 1),
      E₁ * E₂ * E₁⁻¹ * E₂⁻¹ ∈ diagLevel n (ℓ - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 2 - 2 = k := by omega
  rw [e1, e2]
  constructor
  · intro U hU P hP
    have hN : ∀ E ∈ xdLevel n (k + 1), U * E * U⁻¹ ∈ xdLevel n (k + 1) := by
      induction hU using Subgroup.closure_induction'' with
      | mem x hx => exact gen_norm k x hx
      | inv_mem x hx => exact gen_inv_norm k x hx
      | one => intro E hE; simpa using hE
      | mul x y _ _ hx hy =>
        intro E hE
        rw [show x * y * E * (x * y)⁻¹ = x * (y * E * y⁻¹) * x⁻¹ by group]
        exact hx _ (hy _ hE)
    exact hN P (pa_xd k hP)
  · intro E₁ hE₁ E₂ hE₂
    rw [mem_xd_iff] at hE₁ hE₂
    obtain ⟨D₁, hD₁, a, rfl⟩ := hE₁
    obtain ⟨D₂, hD₂, b, rfl⟩ := hE₂
    rw [comm_formula ((isDiagU_iff _).1 hD₁.2) ((isDiagU_iff _).1 hD₂.2)]
    exact (grp k).1 _ (key k D₁ hD₁ b) _ ((grp k).2 _ (key k D₂ hD₂ a))
