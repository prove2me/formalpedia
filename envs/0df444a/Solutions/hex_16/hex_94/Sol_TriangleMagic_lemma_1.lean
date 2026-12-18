-- Prove2me | solution 1 for TriangleMagic.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:33:02.547366+00:00
-- url     : https://prove2.me/submissions/8dc6395d-a79f-4e96-abae-11f81a33ee25

import Mathlib
import Definitions.hex_56.hex_be.Def_TriangleMagic_Basic

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical QThermalClassical.Supplement TriangleMagic Matrix

namespace W77L1

/-! ## Single-qubit Paulis and tensor products -/

lemma sum_prod_univ {Q : Type} [Fintype Q] [DecidableEq Q] (g : Q → Bool → ℂ) :
    ∑ x : Q → Bool, ∏ q, g q (x q) = ∏ q, ∑ b, g q b := by
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) g, Fintype.piFinset_univ]

lemma pauli1_zero : pauli1 0 = 1 := by simp [pauli1]

lemma pauli1_mul_self (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  fin_cases a <;> ext b c <;> cases b <;> cases c <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Fintype.sum_bool, Matrix.one_apply]

lemma pauli1_trace (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Fintype.sum_bool, Matrix.one_apply] <;> norm_num

lemma pauli1_ff (a : Fin 4) : pauli1 a false false = if a = 0 ∨ a = 3 then 1 else 0 := by
  fin_cases a <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

lemma pauli1_ft (a : Fin 4) (ha : a = 0 ∨ a = 3) : pauli1 a false true = 0 := by
  rcases ha with rfl | rfl <;> simp [pauli1, QAlgorithms.pauliZ]

lemma pauli1_tf (a : Fin 4) (ha : a = 0 ∨ a = 3) : pauli1 a true false = 0 := by
  rcases ha with rfl | rfl <;> simp [pauli1, QAlgorithms.pauliZ]

lemma tensorOp_mul {Q : Type} [Fintype Q] [DecidableEq Q] (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a c
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact sum_prod_univ (fun q b => M q (a q) b * N q b (c q))

lemma tensorOp_one {Q : Type} [Fintype Q] [DecidableEq Q] :
    tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a c
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  exact ⟨fun h => funext h, fun h q => by rw [h]⟩

lemma trace_tensorOp {Q : Type} [Fintype Q] [DecidableEq Q] (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  exact sum_prod_univ (fun q b => M q b b)

lemma pauliOp_zero {Q : Type} [Fintype Q] [DecidableEq Q] : pauliOp (0 : PauliWord Q) = 1 := by
  simp only [pauliOp, Pi.zero_apply, pauli1_zero]
  exact tensorOp_one

lemma pauliOp_mul_self {Q : Type} [Fintype Q] [DecidableEq Q] (P : PauliWord Q) :
    pauliOp P * pauliOp P = 1 := by
  rw [pauliOp, tensorOp_mul]
  simp only [pauli1_mul_self]
  exact tensorOp_one

lemma trace_pauliOp_ne {Q : Type} [Fintype Q] [DecidableEq Q] (P : PauliWord Q) (hP : P ≠ 0) :
    (pauliOp P).trace = 0 := by
  rw [pauliOp, trace_tensorOp]
  obtain ⟨q, hq⟩ : ∃ q, P q ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (funext h)
  apply Finset.prod_eq_zero (Finset.mem_univ q)
  rw [pauli1_trace, if_neg hq]

/-! ## Stabilizer groups -/

/-- The defining properties of the stabilizer group of a pure stabilizer state (without the
cardinality condition). -/
def SG {Q : Type} [Fintype Q] [DecidableEq Q] (S : Set (Op Q)) : Prop :=
  S ⊆ pauliGroup Q ∧ (1 : Op Q) ∈ S ∧ (∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) ∧
    (∀ g ∈ S, ∀ h ∈ S, Commute g h) ∧ (-1 : Op Q) ∉ S

lemma pauliGroup_finite (Q : Type) [Fintype Q] [DecidableEq Q] : (pauliGroup Q).Finite := by
  have : pauliGroup Q = Set.range (fun jP : Fin 4 × PauliWord Q =>
      (Complex.I ^ (jP.1 : ℕ)) • pauliOp jP.2) := by
    ext M
    simp only [pauliGroup, Set.mem_setOf_eq, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨j, P, rfl⟩
      exact ⟨j, P, rfl⟩
    · rintro ⟨j, P, rfl⟩
      exact ⟨j, P, rfl⟩
  rw [this]
  exact Set.finite_range _

lemma SG.finite {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) :
    S.Finite :=
  (pauliGroup_finite Q).subset hS.1

lemma I_pow_sq (j : ℕ) : (Complex.I ^ j) ^ 2 = 1 ∨ (Complex.I ^ j) ^ 2 = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq]
  rcases Nat.even_or_odd j with h | h
  · left; exact h.neg_one_pow
  · right; exact h.neg_one_pow

lemma SG.sq {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) {g : Op Q}
    (hg : g ∈ S) : g * g = 1 := by
  obtain ⟨j, P, rfl⟩ := hS.1 hg
  have hgg : ((Complex.I ^ (j : ℕ)) • pauliOp P) * ((Complex.I ^ (j : ℕ)) • pauliOp P) =
      ((Complex.I ^ (j : ℕ)) ^ 2) • (1 : Op Q) := by
    rw [smul_mul_smul_comm, pauliOp_mul_self, ← pow_two]
  rw [hgg]
  rcases I_pow_sq (j : ℕ) with h | h
  · rw [h, one_smul]
  · exfalso
    apply hS.2.2.2.2
    have := hS.2.2.1 _ hg _ hg
    rw [hgg, h, neg_one_smul] at this
    exact this

lemma SG.trace {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) {g : Op Q}
    (hg : g ∈ S) (hg1 : g ≠ 1) : g.trace = 0 := by
  obtain ⟨j, P, rfl⟩ := hS.1 hg
  by_cases hP : P = 0
  · exfalso
    subst hP
    rw [pauliOp_zero] at hg hg1
    have hsq := hS.sq hg
    rw [smul_mul_smul_comm, one_mul] at hsq
    have hsq' : Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ) = 1 := by
      have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
      simpa using this
    rcases mul_self_eq_one_iff.mp hsq' with h2 | h2
    · exact hg1 (by rw [h2, one_smul])
    · apply hS.2.2.2.2
      rw [h2, neg_one_smul] at hg
      exact hg
  · rw [Matrix.trace_smul, trace_pauliOp_ne P hP, smul_zero]


/-! ## The averaging projector of a stabilizer group -/

/-- `Π_S = |S|⁻¹ Σ_{g ∈ S} g`. -/
noncomputable def avgP {Q : Type} [Fintype Q] [DecidableEq Q] (S : Set (Op Q)) (hf : S.Finite) :
    Op Q :=
  ((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g

section avg

variable {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)}

lemma card_ne_zero_of_SG (hS : SG S) (hf : S.Finite) : (hf.toFinset.card : ℂ) ≠ 0 := by
  have : 0 < hf.toFinset.card := Finset.card_pos.mpr ⟨1, by simpa using hS.2.1⟩
  exact_mod_cast this.ne'

lemma avgP_mul_left (hS : SG S) (hf : S.Finite) {h : Op Q} (hh : h ∈ S) :
    h * avgP S hf = avgP S hf := by
  unfold avgP
  rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1
  apply Finset.sum_nbij' (fun g => h * g) (fun g => h * g)
  · intro g hg
    simp only [Set.Finite.mem_toFinset] at hg ⊢
    exact hS.2.2.1 h hh g hg
  · intro g hg
    simp only [Set.Finite.mem_toFinset] at hg ⊢
    exact hS.2.2.1 h hh g hg
  · intro g _
    rw [← mul_assoc, hS.sq hh, one_mul]
  · intro g _
    rw [← mul_assoc, hS.sq hh, one_mul]
  · intro g _
    rfl

lemma avgP_idem (hS : SG S) (hf : S.Finite) : avgP S hf * avgP S hf = avgP S hf := by
  have e : avgP S hf * avgP S hf =
      ((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g * avgP S hf := by
    calc avgP S hf * avgP S hf =
        (((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g) * avgP S hf := rfl
      _ = _ := by rw [Matrix.smul_mul, Finset.sum_mul]
  rw [e]
  have : ∀ g ∈ hf.toFinset, g * avgP S hf = avgP S hf := by
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact avgP_mul_left hS hf hg
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (card_ne_zero_of_SG hS hf), one_smul]

lemma avgP_fix (hS : SG S) (hf : S.Finite) (v : (Q → Bool) → ℂ) (hv : ∀ g ∈ S, g *ᵥ v = v) :
    avgP S hf *ᵥ v = v := by
  unfold avgP
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  have : ∀ g ∈ hf.toFinset, g *ᵥ v = v := by
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact hv g hg
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (card_ne_zero_of_SG hS hf), one_smul]

lemma avgP_inv (hS : SG S) (hf : S.Finite) (v : (Q → Bool) → ℂ) {h : Op Q} (hh : h ∈ S) :
    h *ᵥ (avgP S hf *ᵥ v) = avgP S hf *ᵥ v := by
  rw [Matrix.mulVec_mulVec, avgP_mul_left hS hf hh]

lemma avgP_trace (hS : SG S) (hf : S.Finite) :
    (avgP S hf).trace = (2 : ℂ) ^ Fintype.card Q / (hf.toFinset.card : ℂ) := by
  unfold avgP
  rw [Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_single (1 : Op Q)]
  · rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, smul_eq_mul]
    push_cast
    ring
  · intro g hg hg1
    rw [Set.Finite.mem_toFinset] at hg
    exact hS.trace hg hg1
  · intro h
    exact absurd (by simpa using hS.2.1) h

lemma avgP_finrank (hS : SG S) (hf : S.Finite) :
    (Module.finrank ℂ (LinearMap.range (Matrix.toLin' (avgP S hf))) : ℂ) =
      (2 : ℂ) ^ Fintype.card Q / (hf.toFinset.card : ℂ) := by
  have hidem : IsIdempotentElem (Matrix.toLin' (avgP S hf)) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, avgP_idem hS hf]
  rw [← avgP_trace hS hf, ← Matrix.trace_toLin'_eq,
    ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hidem).trace]

end avg


lemma stab_range {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S)
    (hf : S.Finite) (hcard : S.ncard = 2 ^ Fintype.card Q) (ψ : (Q → Bool) → ℂ) (hψ0 : ψ ≠ 0)
    (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ) (v : (Q → Bool) → ℂ) : ∃ c : ℂ, avgP S hf *ᵥ v = c • ψ := by
  have hrank : Module.finrank ℂ (LinearMap.range (toLin' (avgP S hf))) = 1 := by
    have h := avgP_finrank hS hf
    rw [← Set.ncard_eq_toFinset_card S hf, hcard] at h
    push_cast at h
    rw [div_self (pow_ne_zero _ two_ne_zero)] at h
    exact_mod_cast h
  have hψmem : ψ ∈ LinearMap.range (toLin' (avgP S hf)) :=
    ⟨ψ, by rw [toLin'_apply, avgP_fix hS hf ψ hfix]⟩
  have hvmem : avgP S hf *ᵥ v ∈ LinearMap.range (toLin' (avgP S hf)) :=
    ⟨v, by rw [toLin'_apply]⟩
  have hne : (⟨ψ, hψmem⟩ : LinearMap.range (toLin' (avgP S hf))) ≠ 0 := by
    intro h
    apply hψ0
    exact congrArg Subtype.val h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hrank ⟨_, hvmem⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm


/-! ## Overlaps of stabilizer states -/

lemma pauli1_conjTranspose (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  fin_cases a <;> ext b c <;> cases b <;> cases c <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.one_apply]

lemma pauliOp_conjTranspose {Q : Type} [Fintype Q] [DecidableEq Q] (P : PauliWord Q) :
    (pauliOp P)ᴴ = pauliOp P := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliOp, tensorOp, Matrix.of_apply, star_prod]
  apply Finset.prod_congr rfl
  intro q _
  have := congrFun (congrFun (pauli1_conjTranspose (P q)) (a q)) (b q)
  rw [Matrix.conjTranspose_apply] at this
  exact this

lemma pauli1_trace_mul (a b : Fin 4) : (pauli1 a * pauli1 b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply] <;> norm_num

lemma trace_pauliOp_mul {Q : Type} [Fintype Q] [DecidableEq Q] (P R : PauliWord Q) :
    (pauliOp P * pauliOp R).trace = if P = R then (2 : ℂ) ^ Fintype.card Q else 0 := by
  rw [pauliOp, pauliOp, tensorOp_mul, trace_tensorOp]
  simp only [pauli1_trace_mul]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨q, hq⟩ : ∃ q, P q ≠ R q := by
      by_contra h'
      push Not at h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [if_neg hq])

section ovlsec

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma SG.herm {S : Set (Op Q)} (hS : SG S) {g : Op Q} (hg : g ∈ S) : gᴴ = g := by
  have hsq := hS.sq hg
  obtain ⟨j, P, rfl⟩ := hS.1 hg
  rw [smul_mul_smul_comm, pauliOp_mul_self] at hsq
  have hc : Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ) = 1 := by
    have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
    simpa using this
  rw [Matrix.conjTranspose_smul, pauliOp_conjTranspose]
  congr 1
  rcases mul_self_eq_one_iff.mp hc with h | h
  · rw [h, star_one]
  · rw [h, star_neg, star_one]

lemma avgP_herm {S : Set (Op Q)} (hS : SG S) (hf : S.Finite) : (avgP S hf)ᴴ = avgP S hf := by
  unfold avgP
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact hS.herm hg

lemma dot_herm (A : Op Q) (hA : Aᴴ = A) (x y : (Q → Bool) → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hA]

/-- The projector of a stabilizer state is the average of its stabilizer group. -/
lemma proj_eq_avgP (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) : proj ψ = avgP S hf := by
  have hψ0 : ψ ≠ 0 := by
    intro h0
    rw [h0] at hn
    simp at hn
  have hψψ : star ψ ⬝ᵥ ψ = 1 := by
    simp only [dotProduct, Pi.star_apply]
    have : ∀ x, star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [this]
    rw [← Complex.ofReal_sum, hn, Complex.ofReal_one]
  have hAv : ∀ v, avgP S hf *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
    intro v
    obtain ⟨c, hc⟩ := stab_range hS hf hcard ψ hψ0 hfix v
    have h1 : star ψ ⬝ᵥ (avgP S hf *ᵥ v) = c := by
      rw [hc, dotProduct_smul, hψψ, smul_eq_mul, mul_one]
    have h2 : star ψ ⬝ᵥ (avgP S hf *ᵥ v) = star ψ ⬝ᵥ v := by
      rw [dot_herm _ (avgP_herm hS hf), avgP_fix hS hf ψ hfix]
    rw [hc, ← h1, h2]
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hAv, proj, vecMulVec_mulVec, op_smul_eq_smul]

lemma ovl_proj (ψ φ : (Q → Bool) → ℂ) :
    ovl (proj ψ) (proj φ) = Complex.normSq (star ψ ⬝ᵥ φ) := by
  simp only [ovl, proj, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply,
    Pi.star_apply, dotProduct]
  have key : ∑ i, ∑ j, ψ i * star (ψ j) * (φ j * star (φ i)) =
      ((Complex.normSq (∑ x, star (ψ x) * φ x) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_mul, Complex.star_def, Complex.conj_conj]
    ring
  rw [key, Complex.ofReal_re]


lemma pauliOp_ne_zero (P : PauliWord Q) : pauliOp P ≠ 0 := by
  intro h
  have := pauliOp_mul_self P
  rw [h, zero_mul] at this
  have h2 := congrFun (congrFun this (fun _ => false)) (fun _ => false)
  simp at h2

lemma I_pow_pm (S : Set (Op Q)) (hS : SG S) (j : Fin 4) (P : PauliWord Q)
    (h : (Complex.I ^ (j : ℕ)) • pauliOp P ∈ S) :
    Complex.I ^ (j : ℕ) = 1 ∨ Complex.I ^ (j : ℕ) = -1 := by
  have hsq := hS.sq h
  rw [smul_mul_smul_comm, pauliOp_mul_self] at hsq
  have hc : Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ) = 1 := by
    have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
    simpa using this
  exact mul_self_eq_one_iff.mp hc

lemma trace_one_Q : (1 : Op Q).trace = (2 : ℂ) ^ Fintype.card Q := by
  rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool]
  push_cast
  ring

lemma trace_pair {S T : Set (Op Q)} (hS : SG S) (hT : SG T) {g h : Op Q} (hg : g ∈ S)
    (hh : h ∈ T) :
    (g * h).trace.re = (if h = g then (2 : ℝ) ^ Fintype.card Q else 0) +
      (if h = -g then -(2 : ℝ) ^ Fintype.card Q else 0) := by
  obtain ⟨a, P, rfl⟩ := hS.1 hg
  obtain ⟨b, R, rfl⟩ := hT.1 hh
  have hP0 := pauliOp_ne_zero P
  have ha := I_pow_pm S hS a P hg
  have hb := I_pow_pm T hT b R hh
  by_cases hPR : P = R
  · subst hPR
    have e : ((Complex.I ^ (a : ℕ)) • pauliOp P) * ((Complex.I ^ (b : ℕ)) • pauliOp P) =
        (Complex.I ^ (a : ℕ) * Complex.I ^ (b : ℕ)) • (1 : Op Q) := by
      rw [smul_mul_smul_comm, pauliOp_mul_self]
    rw [e, Matrix.trace_smul, trace_one_Q, smul_eq_mul]
    have hne : (-1 : ℂ) • pauliOp P ≠ (1 : ℂ) • pauliOp P := by
      intro h
      apply hP0
      have : (2 : ℂ) • pauliOp P = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← one_smul ℂ (pauliOp P)]
        rw [← h, neg_one_smul, neg_add_cancel]
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    have hnn : ∀ c : ℂ, c ≠ 0 → c • pauliOp P ≠ -(c • pauliOp P) := by
      intro c hc h
      have : (2 : ℂ) • (c • pauliOp P) = 0 := by
        rw [two_smul]
        nth_rewrite 2 [h]
        exact add_neg_cancel _
      rcases smul_eq_zero.mp this with h2 | h2
      · exact two_ne_zero h2
      · rcases smul_eq_zero.mp h2 with h3 | h3
        · exact hc h3
        · exact hP0 h3
    have h2re : ((2 : ℂ) ^ Fintype.card Q).re = (2 : ℝ) ^ Fintype.card Q := by
      rw [show (2 : ℂ) ^ Fintype.card Q = (((2 : ℝ) ^ Fintype.card Q : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · rw [if_pos rfl, if_neg (hnn 1 one_ne_zero)]
      simp [h2re]
    · rw [if_neg hne, if_pos (by rw [neg_one_smul, one_smul])]
      simp [h2re]
    · rw [if_neg (Ne.symm hne), if_pos (by rw [neg_one_smul, one_smul, neg_neg])]
      simp [h2re]
    · rw [if_pos rfl, if_neg (hnn (-1) (by norm_num))]
      simp [h2re]
  · have e : ((Complex.I ^ (a : ℕ)) • pauliOp P) * ((Complex.I ^ (b : ℕ)) • pauliOp R) =
        (Complex.I ^ (a : ℕ) * Complex.I ^ (b : ℕ)) • (pauliOp P * pauliOp R) := by
      rw [smul_mul_smul_comm]
    rw [e, Matrix.trace_smul, trace_pauliOp_mul, if_neg hPR, smul_zero, Complex.zero_re]
    have t1 : (pauliOp P * ((Complex.I ^ (b : ℕ)) • pauliOp R)).trace = 0 := by
      rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliOp_mul, if_neg hPR, smul_zero]
    have t2 : (pauliOp P * ((Complex.I ^ (a : ℕ)) • pauliOp P)).trace =
        Complex.I ^ (a : ℕ) * (2 : ℂ) ^ Fintype.card Q := by
      rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliOp_mul, if_pos rfl, smul_eq_mul]
    have hIa : Complex.I ^ (a : ℕ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have h2 : (2 : ℂ) ^ Fintype.card Q ≠ 0 := pow_ne_zero _ two_ne_zero
    have hne1 : (Complex.I ^ (b : ℕ)) • pauliOp R ≠ (Complex.I ^ (a : ℕ)) • pauliOp P := by
      intro h
      have h1 : (pauliOp P * ((Complex.I ^ (b : ℕ)) • pauliOp R)).trace =
          (pauliOp P * ((Complex.I ^ (a : ℕ)) • pauliOp P)).trace := by rw [h]
      rw [t1, t2] at h1
      exact mul_ne_zero hIa h2 h1.symm
    have hne2 : (Complex.I ^ (b : ℕ)) • pauliOp R ≠ -((Complex.I ^ (a : ℕ)) • pauliOp P) := by
      intro h
      have h1 := congrArg (fun M => (pauliOp P * M).trace) h
      simp only [Matrix.mul_neg, Matrix.trace_neg] at h1
      rw [t1, t2] at h1
      exact mul_ne_zero hIa h2 (neg_eq_zero.mp h1.symm)
    rw [if_neg hne1, if_neg hne2]
    simp

open scoped Classical in
/-- `Σ_{g ∈ S, h ∈ T} Re Tr(gh) = 2^N (|S ∩ T| − |S ∩ (−T)|)`. -/
lemma sum_trace_pair {S T : Set (Op Q)} (hS : SG S) (hT : SG T) (hfS : S.Finite)
    (hfT : T.Finite) :
    ∑ g ∈ hfS.toFinset, ∑ h ∈ hfT.toFinset, (g * h).trace.re =
      (2 : ℝ) ^ Fintype.card Q * (((hfS.toFinset.filter (fun g => g ∈ T)).card : ℝ) -
        ((hfS.toFinset.filter (fun g => -g ∈ T)).card : ℝ)) := by
  classical
  have inner : ∀ g ∈ hfS.toFinset, ∑ h ∈ hfT.toFinset, (g * h).trace.re =
      (if g ∈ T then (2 : ℝ) ^ Fintype.card Q else 0) +
        (if -g ∈ T then -(2 : ℝ) ^ Fintype.card Q else 0) := by
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    rw [Finset.sum_congr rfl (fun h hh => trace_pair hS hT hg ((Set.Finite.mem_toFinset hfT).mp hh)),
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Set.Finite.mem_toFinset]
  rw [Finset.sum_congr rfl inner, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite,
    Finset.sum_const_zero, Finset.sum_const_zero, add_zero, add_zero, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

open scoped Classical in
lemma ovl_formula (ψ φ : (Q → Bool) → ℂ) (S T : Set (Op Q)) (hS : SG S) (hT : SG T)
    (hfS : S.Finite) (hfT : T.Finite)
    (hcS : S.ncard = 2 ^ Fintype.card Q) (hcT : T.ncard = 2 ^ Fintype.card Q)
    (hfixS : ∀ g ∈ S, g *ᵥ ψ = ψ) (hfixT : ∀ g ∈ T, g *ᵥ φ = φ)
    (hnS : ∑ a, ‖ψ a‖ ^ 2 = 1) (hnT : ∑ a, ‖φ a‖ ^ 2 = 1) :
    ovl (proj ψ) (proj φ) = (((hfS.toFinset.filter (fun g => g ∈ T)).card : ℝ) -
        ((hfS.toFinset.filter (fun g => -g ∈ T)).card : ℝ)) / (2 : ℝ) ^ Fintype.card Q := by
  rw [proj_eq_avgP ψ S hS hfS hcS hfixS hnS, proj_eq_avgP φ T hT hfT hcT hfixT hnT]
  have hcS' : (hfS.toFinset.card : ℂ) = (2 : ℂ) ^ Fintype.card Q := by
    rw [← Set.ncard_eq_toFinset_card S hfS, hcS]
    push_cast
    ring
  have hcT' : (hfT.toFinset.card : ℂ) = (2 : ℂ) ^ Fintype.card Q := by
    rw [← Set.ncard_eq_toFinset_card T hfT, hcT]
    push_cast
    ring
  simp only [ovl, avgP]
  rw [hcS', hcT', Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul_sum, smul_smul,
    Matrix.trace_smul, Matrix.trace_sum]
  simp only [Matrix.trace_sum]
  have e : ((2 : ℂ) ^ Fintype.card Q)⁻¹ * ((2 : ℂ) ^ Fintype.card Q)⁻¹ =
      ((((2 : ℝ) ^ Fintype.card Q)⁻¹ * ((2 : ℝ) ^ Fintype.card Q)⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [Complex.re_sum]
  rw [sum_trace_pair hS hT hfS hfT]
  have h2 : (2 : ℝ) ^ Fintype.card Q ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp


lemma neg_not_mem (ψ φ : (Q → Bool) → ℂ) (S T : Set (Op Q)) (hS : SG S)
    (hfixS : ∀ g ∈ S, g *ᵥ ψ = ψ) (hfixT : ∀ g ∈ T, g *ᵥ φ = φ)
    (hne : ovl (proj ψ) (proj φ) ≠ 0) : ∀ g ∈ S, -g ∉ T := by
  intro g hg hgT
  apply hne
  have h1 : g *ᵥ φ = -φ := by
    have := hfixT _ hgT
    rw [Matrix.neg_mulVec] at this
    calc g *ᵥ φ = -(-(g *ᵥ φ)) := (neg_neg _).symm
      _ = -φ := by rw [this]
  have h2 : star ψ ⬝ᵥ φ = -(star ψ ⬝ᵥ φ) := by
    have := dot_herm g (hS.herm hg) ψ φ
    rw [h1, hfixS g hg, dotProduct_neg] at this
    exact this.symm
  have h3 : star ψ ⬝ᵥ φ = 0 := by
    have : (2 : ℂ) * (star ψ ⬝ᵥ φ) = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  rw [ovl_proj, h3, map_zero]

lemma inter_SG {S T : Set (Op Q)} (hS : SG S) (hT : SG T) : SG (S ∩ T) :=
  ⟨fun g hg => hS.1 hg.1, ⟨hS.2.1, hT.2.1⟩,
    fun g hg h hh => ⟨hS.2.2.1 g hg.1 h hh.1, hT.2.2.1 g hg.2 h hh.2⟩,
    fun g hg h hh => hS.2.2.2.1 g hg.1 h hh.1, fun h => hS.2.2.2.2 h.1⟩

lemma card_pow_two {G : Set (Op Q)} (hG : SG G) (hf : G.Finite) :
    ∃ j : ℕ, hf.toFinset.card = 2 ^ j := by
  have h := avgP_finrank hG hf
  have hc := card_ne_zero_of_SG hG hf
  have h2 : (Module.finrank ℂ (LinearMap.range (toLin' (avgP G hf))) : ℂ) *
      (hf.toFinset.card : ℂ) = (2 : ℂ) ^ Fintype.card Q := by
    rw [h]
    field_simp
  have h3 : Module.finrank ℂ (LinearMap.range (toLin' (avgP G hf))) * hf.toFinset.card =
      2 ^ Fintype.card Q := by
    exact_mod_cast h2
  have hdvd : hf.toFinset.card ∣ 2 ^ Fintype.card Q := ⟨_, by rw [← h3, mul_comm]⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨j, hj⟩

open scoped Classical in
lemma index_two {S₁ S₂ T : Set (Op Q)} (h1 : SG S₁) (h2 : SG S₂) (hT : SG T) (hf1 : S₁.Finite)
    (hB : 2 * (hf1.toFinset.filter (fun g => g ∈ S₂)).card = hf1.toFinset.card) :
    (hf1.toFinset.filter (fun g => g ∈ T)).card ≤
      2 * (hf1.toFinset.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card := by
  set S1f := hf1.toFinset with hS1f
  have hA : (S1f.filter (fun g => g ∈ T)).card =
      (S1f.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card + (S1f.filter (fun g => g ∈ T ∧ g ∉ S₂)).card := by
    have := Finset.card_filter_add_card_filter_not (s := S1f.filter (fun g => g ∈ T))
      (fun g => g ∈ S₂)
    rw [Finset.filter_filter, Finset.filter_filter] at this
    rw [← this]
    congr 2 <;> (ext g; simp only [Finset.mem_filter]; tauto)
  by_cases hex : ∃ a₀ ∈ S1f, a₀ ∈ T ∧ a₀ ∉ S₂
  · obtain ⟨a₀, ha₀S, ha₀T, ha₀n⟩ := hex
    have ha₀S' : a₀ ∈ S₁ := (Set.Finite.mem_toFinset hf1).mp ha₀S
    have hkey : ∀ a ∈ S1f, a ∉ S₂ → a₀ * a ∈ S₂ := by
      intro a ha han
      set Bf := S1f.filter (fun g => g ∈ S₂) with hBf
      set Cf := S1f.filter (fun g => g ∉ S₂) with hCf
      have hcard : Bf.card = Cf.card := by
        have h3 : Bf.card + Cf.card = S1f.card :=
          Finset.card_filter_add_card_filter_not (s := S1f) (fun g => g ∈ S₂)
        omega
      have hmaps : ∀ b (hb : b ∈ Bf), a₀ * b ∈ Cf := by
        intro b hb
        rw [hBf, Finset.mem_filter] at hb
        rw [hCf, Finset.mem_filter]
        have hbS : b ∈ S₁ := (Set.Finite.mem_toFinset hf1).mp hb.1
        refine ⟨(Set.Finite.mem_toFinset hf1).mpr (h1.2.2.1 a₀ ha₀S' b hbS), ?_⟩
        intro hm
        apply ha₀n
        have : a₀ * b * b = a₀ := by rw [mul_assoc, h1.sq hbS, mul_one]
        rw [← this]
        exact h2.2.2.1 _ hm _ hb.2
      have hinj : ∀ b₁ b₂ (hb₁ : b₁ ∈ Bf) (hb₂ : b₂ ∈ Bf), a₀ * b₁ = a₀ * b₂ → b₁ = b₂ := by
        intro b₁ b₂ _ _ h
        have := congrArg (fun M => a₀ * M) h
        simp only [← mul_assoc, h1.sq ha₀S', one_mul] at this
        exact this
      have haC : a ∈ Cf := by
        rw [hCf, Finset.mem_filter]
        exact ⟨ha, han⟩
      obtain ⟨b, hb, hab⟩ := Finset.surj_on_of_inj_on_of_card_le (fun b _ => a₀ * b) hmaps hinj
        (le_of_eq hcard.symm) a haC
      rw [hab, ← mul_assoc, h1.sq ha₀S', one_mul]
      rw [hBf, Finset.mem_filter] at hb
      exact hb.2
    have hDE : (S1f.filter (fun g => g ∈ T ∧ g ∉ S₂)).card ≤
        (S1f.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card := by
      apply Finset.card_le_card_of_injOn (fun a => a₀ * a)
      · intro a ha
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha
        simp only [Finset.coe_filter, Set.mem_setOf_eq]
        have haS : a ∈ S₁ := (Set.Finite.mem_toFinset hf1).mp ha.1
        refine ⟨(Set.Finite.mem_toFinset hf1).mpr (h1.2.2.1 a₀ ha₀S' a haS), hkey a ha.1 ha.2.2,
          hT.2.2.1 a₀ ha₀T a ha.2.1⟩
      · intro b₁ hb₁ b₂ hb₂ h
        have := congrArg (fun M => a₀ * M) h
        simp only [← mul_assoc, h1.sq ha₀S', one_mul] at this
        exact this
    omega
  · push Not at hex
    have hD : (S1f.filter (fun g => g ∈ T ∧ g ∉ S₂)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g hg hgg
      exact hgg.2 (hex g hg hgg.1)
    omega

end ovlsec

end W77L1

open W77L1 in
open scoped Classical in
theorem solution {n : ℕ} (ψ₁ ψ₂ φ : Ket n) (h₁ : IsStabilizerState ψ₁)
    (h₂ : IsStabilizerState ψ₂) (hφ : IsStabilizerState φ)
    (h12 : ovl (proj ψ₁) (proj ψ₂) = 1 / 2)
    (h1φ : ovl (proj ψ₁) (proj φ) ≠ 0) (h2φ : ovl (proj ψ₂) (proj φ) ≠ 0) :
    ovl (proj ψ₁) (proj φ) / ovl (proj ψ₂) (proj φ) ∈ ({1 / 2, 1, 2} : Set ℝ) := by
  obtain ⟨hn1, S₁, hs1, h11, hm1, hc1, hneg1, hcard1, hfix1⟩ := h₁
  obtain ⟨hn2, S₂, hs2, h12', hm2, hc2, hneg2, hcard2, hfix2⟩ := h₂
  obtain ⟨hnT, T, hsT, h1T, hmT, hcT, hnegT, hcardT, hfixT⟩ := hφ
  have hG1 : SG S₁ := ⟨hs1, h11, hm1, hc1, hneg1⟩
  have hG2 : SG S₂ := ⟨hs2, h12', hm2, hc2, hneg2⟩
  have hGT : SG T := ⟨hsT, h1T, hmT, hcT, hnegT⟩
  have hf1 := hG1.finite
  have hf2 := hG2.finite
  have hfT := hGT.finite
  have hov12 := ovl_formula ψ₁ ψ₂ S₁ S₂ hG1 hG2 hf1 hf2 hcard1 hcard2 hfix1 hfix2 hn1 hn2
  have hov1 := ovl_formula ψ₁ φ S₁ T hG1 hGT hf1 hfT hcard1 hcardT hfix1 hfixT hn1 hnT
  have hov2 := ovl_formula ψ₂ φ S₂ T hG2 hGT hf2 hfT hcard2 hcardT hfix2 hfixT hn2 hnT
  have hne12 : ovl (proj ψ₁) (proj ψ₂) ≠ 0 := by rw [h12]; norm_num
  have hz : ∀ (ψ χ : Ket n) (A B : Set (Op (Fin n))) (hA : SG A) (hfA : A.Finite),
      (∀ g ∈ A, g *ᵥ ψ = ψ) → (∀ g ∈ B, g *ᵥ χ = χ) → ovl (proj ψ) (proj χ) ≠ 0 →
      (hfA.toFinset.filter (fun g => -g ∈ B)).card = 0 := by
    intro ψ χ A B hA hfA hfa hfb hne
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g hg
    exact neg_not_mem ψ χ A B hA hfa hfb hne g ((Set.Finite.mem_toFinset hfA).mp hg)
  rw [hz ψ₁ ψ₂ S₁ S₂ hG1 hf1 hfix1 hfix2 hne12, Nat.cast_zero, sub_zero] at hov12
  rw [hz ψ₁ φ S₁ T hG1 hf1 hfix1 hfixT h1φ, Nat.cast_zero, sub_zero] at hov1
  rw [hz ψ₂ φ S₂ T hG2 hf2 hfix2 hfixT h2φ, Nat.cast_zero, sub_zero] at hov2
  have hN : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hcS1 : hf1.toFinset.card = 2 ^ n := by
    rw [← Set.ncard_eq_toFinset_card S₁ hf1, hcard1, hN]
  have hcS2 : hf2.toFinset.card = 2 ^ n := by
    rw [← Set.ncard_eq_toFinset_card S₂ hf2, hcard2, hN]
  have hB : 2 * (hf1.toFinset.filter (fun g => g ∈ S₂)).card = hf1.toFinset.card := by
    rw [h12, hN] at hov12
    have h2 : ((2 * (hf1.toFinset.filter (fun g => g ∈ S₂)).card : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      field_simp at hov12
      linarith
    rw [hcS1]
    exact_mod_cast h2
  have hsame : (hf2.toFinset.filter (fun g => g ∈ S₁)) = (hf1.toFinset.filter (fun g => g ∈ S₂)) := by
    ext g
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    tauto
  have hB' : 2 * (hf2.toFinset.filter (fun g => g ∈ S₁)).card = hf2.toFinset.card := by
    rw [hsame, hB, hcS1, hcS2]
  have hx := index_two hG1 hG2 hGT hf1 hB
  have hy := index_two hG2 hG1 hGT hf2 hB'
  have hsub1 : (hf1.toFinset.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card ≤
      (hf2.toFinset.filter (fun g => g ∈ T)).card := by
    apply Finset.card_le_card
    intro g hg
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hg ⊢
    exact ⟨hg.2.1, hg.2.2⟩
  have hsub2 : (hf2.toFinset.filter (fun g => g ∈ S₁ ∧ g ∈ T)).card ≤
      (hf1.toFinset.filter (fun g => g ∈ T)).card := by
    apply Finset.card_le_card
    intro g hg
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hg ⊢
    exact ⟨hg.2.1, hg.2.2⟩
  have hpow : ∀ (A : Set (Op (Fin n))) (hA : SG A) (hfA : A.Finite),
      ∃ j : ℕ, (hfA.toFinset.filter (fun g => g ∈ T)).card = 2 ^ j := by
    intro A hA hfA
    obtain ⟨j, hj⟩ := card_pow_two (inter_SG hA hGT) (hfA.inter_of_left T)
    refine ⟨j, ?_⟩
    rw [← hj]
    congr 1
    ext g
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff]
  obtain ⟨a, ha⟩ := hpow S₁ hG1 hf1
  obtain ⟨b, hb⟩ := hpow S₂ hG2 hf2
  rw [ha] at hov1 hx hsub2
  rw [hb] at hov2 hy hsub1
  have hab1 : 2 ^ a ≤ 2 ^ (b + 1) := by rw [pow_succ]; omega
  have hab2 : 2 ^ b ≤ 2 ^ (a + 1) := by rw [pow_succ]; omega
  have hle1 : a ≤ b + 1 := (Nat.pow_le_pow_iff_right (by norm_num)).mp hab1
  have hle2 : b ≤ a + 1 := (Nat.pow_le_pow_iff_right (by norm_num)).mp hab2
  rw [hov1, hov2]
  have h2n : (2 : ℝ) ^ Fintype.card (Fin n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have e : ((2 ^ a : ℕ) : ℝ) / (2 : ℝ) ^ Fintype.card (Fin n) /
      (((2 ^ b : ℕ) : ℝ) / (2 : ℝ) ^ Fintype.card (Fin n)) = (2 : ℝ) ^ a / (2 : ℝ) ^ b := by
    push_cast
    field_simp
  rw [e]
  rcases (show a = b + 1 ∨ a = b ∨ b = a + 1 by omega) with h | h | h
  · subst h
    right; right
    rw [pow_succ]
    field_simp
    exact Set.mem_singleton _
  · subst h
    right; left
    field_simp
  · subst h
    left
    rw [pow_succ]
    field_simp
