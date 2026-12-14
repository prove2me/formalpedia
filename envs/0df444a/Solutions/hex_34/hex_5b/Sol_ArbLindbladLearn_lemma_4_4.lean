-- Prove2me | solution 1 for ArbLindbladLearn.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:14:47.148693+00:00
-- url     : https://prove2.me/submissions/b632a6a4-ec97-47a7-9338-db1cd903f4ea

import Definitions.hex_c1.hex_44.Def_ArbLindbladLearn_snapshot
import Definitions.hex_5d.hex_59.Def_ArbLindbladLearn_signal
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Mathlib
import Definitions.hex_9f.hex_78.Def_ArbLindbladLearn_Stab
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib

set_option autoImplicit false
open scoped Matrix Kronecker
open LindbladTolerant.Testing ArbLindbladLearn
noncomputable section

namespace StabilizerMoment
open LindbladTolerant.Testing.PL
variable {n : ℕ}

lemma unitL {U : Op (Qubits n)} (h : IsClifford U) : Uᴴ * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp h.1

lemma unitR {U : Op (Qubits n)} (h : IsClifford U) : U * Uᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp h.1

lemma signed {U : Op (Qubits n)} (h : IsClifford U) (p : Pauli n) :
    ∃ b : Pauli n × Bool, U * pauliMatrix p * Uᴴ =
      if b.2 then pauliMatrix b.1 else -pauliMatrix b.1 := by
  obtain ⟨q, z, hz⟩ := h.2 p
  have hh : (z ^ 2) • (1 : Op (Qubits n)) = 1 := by
    calc
      _ = (z • pauliMatrix q) * (z • pauliMatrix q) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliMatrix_mul_self, sq]
      _ = _ := by
        rw [← hz, Matrix.mul_assoc (U * pauliMatrix p), Matrix.mul_assoc U, ← Matrix.mul_assoc Uᴴ,
          ← Matrix.mul_assoc Uᴴ, unitL h, Matrix.one_mul, ← Matrix.mul_assoc (pauliMatrix p),
          pauliMatrix_mul_self, Matrix.one_mul, unitR h]
  have hs : z^2 = 1 := by
    simpa using congrArg (fun A => A (fun _ => false) (fun _ => false)) hh
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · exact ⟨(q, true), by simp [hz]⟩
  · exact ⟨(q, false), by simp [hz]⟩

lemma stab_finite (n : ℕ) : (Stab n).Finite := by
  let F (f : Pauli n → Pauli n × Bool) :=
    ∑ p, pauliCoefficient (zeroProj n) p •
      (if (f p).2 then pauliMatrix (f p).1 else -pauliMatrix (f p).1)
  apply (Set.finite_range F).subset
  rintro _ ⟨U, hU, rfl⟩
  choose f hf using signed hU
  refine ⟨f, ?_⟩
  unfold F
  simp_rw [← hf]
  conv_rhs => rw [pauli_expansion (zeroProj n), Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

lemma cliff_mul {U V : Op (Qubits n)} (hU : IsClifford U) (hV : IsClifford V) :
    IsClifford (U * V) := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, ?_⟩
  intro p
  obtain ⟨q, z, hz⟩ := hV.2 p
  obtain ⟨r, w, hw⟩ := hU.2 q
  refine ⟨r, z * w, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc U, ← Matrix.mul_assoc,
    Matrix.mul_assoc U, hz, Matrix.mul_smul, Matrix.smul_mul, hw, smul_smul]

def sgn (w a : Fin 4) : ℂ := if w = 0 ∨ a = 0 ∨ w = a then 1 else -1

lemma one_term (w a : Fin 4) :
    onePauli w * onePauli a * onePauli w = sgn w a • onePauli a := by
  fin_cases w <;> fin_cases a <;> ext i j <;> cases i <;> cases j <;>
    simp [sgn, onePauli, Matrix.mul_apply]

def phase (w a : Pauli n) := ∏ i, sgn (w i) (a i)

lemma conjugate (w a : Pauli n) :
    pauliMatrix w * pauliMatrix a * pauliMatrix w = phase w a • pauliMatrix a := by
  simp only [pauliMatrix_eq_prodMat, prodMat_mul, one_term, prodMat_smul, phase]

lemma cliff_pauli (p : Pauli n) : IsClifford (pauliMatrix p) := by
  have he := (pauliMatrix_isHermitian p).eq
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, he, pauliMatrix_mul_self]
  · exact fun a => ⟨a, phase p a, by rw [he, conjugate]⟩

lemma phase_sign (w a : Pauli n) : phase w a = 1 ∨ phase w a = -1 := by
  apply sq_eq_one_iff.mp
  rw [phase, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => by unfold sgn; split <;> norm_num

lemma stab_nonempty (n : ℕ) : (Stab n).Nonempty :=
  ⟨_, _, cliff_pauli 0, rfl⟩

local instance stab_type (n : ℕ) : Fintype (Stab n) := (stab_finite n).fintype

lemma count_pos (n : ℕ) : ((Stab n).ncard : ℂ) ≠ 0 := by
  exact_mod_cast ((Set.ncard_pos (stab_finite n)).mpr (stab_nonempty n)).ne'

def avg (n : ℕ) : ((Stab n) → ℂ) →ₗ[ℂ] ℂ where
  toFun F := ((Stab n).ncard : ℂ)⁻¹ * ∑ φ, F φ
  map_add' F G := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' z F := by simp [← Finset.mul_sum, mul_left_comm]

lemma avg_one (n : ℕ) : avg n (fun _ => 1) = 1 := by
  simp [avg]
  exact inv_mul_cancel₀ (count_pos _)

lemma avg_apply {ι : Type} (F : Op (Qubits n) → Op ι) (i j : ι) :
    stabAvg F i j = avg n (fun φ => F φ.val i j) := by
  rw [stabAvg, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  simp [avg, Matrix.sum_apply]

def action {U : Op (Qubits n)} (hU : IsClifford U) (φ : Stab n) : Stab n := by
  refine ⟨U * φ.val * Uᴴ, ?_⟩
  obtain ⟨V,hV,he⟩ := φ.property
  exact ⟨U*V, cliff_mul hU hV, by rw [he, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]⟩

lemma avg_action {U : Op (Qubits n)} (hU : IsClifford U) (F : Op (Qubits n) → ℂ) :
    avg n (fun φ => F (U * φ.val)) = avg n (fun φ => F (φ.val * U)) := by
  have h : Function.Injective (action hU) := by
    intro φ ψ he
    have e := congrArg (fun x : Stab n => Uᴴ * x.val * U) he
    apply Subtype.ext
    simpa only [action, ← Matrix.mul_assoc, unitL hU, Matrix.one_mul,
      Matrix.mul_assoc _ Uᴴ U, Matrix.mul_one] using e
  let e := Equiv.ofBijective (action hU) ⟨h, Finite.surjective_of_injective h⟩
  simp only [avg, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine Finset.sum_equiv e (by simp) ?_
  intro φ _
  change F (U * φ.val) = F (U * φ.val * Uᴴ * U)
  rw [Matrix.mul_assoc _ Uᴴ U, unitL hU, Matrix.mul_one]

end StabilizerMoment
namespace StabilizerMoment
open LindbladTolerant.Testing.PL
variable {n : ℕ}

def rot (p : Pauli n) (z : ℂ) : Op (Qubits n) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (1 + z • pauliMatrix p)

lemma rotate (p : Pauli n) (z : ℂ) (hz : star z = -z) (hz2 : z * z = -1)
    (A : Op (Qubits n)) :
    rot p z * A * (rot p z)ᴴ =
    (1/2 : ℂ) • (A + z • (pauliMatrix p * A) - z • (A * pauliMatrix p) +
      pauliMatrix p * A * pauliMatrix p) := by
  have h : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1/2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [rot, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    (pauliMatrix_isHermitian _).eq, Matrix.conjTranspose_one, star_inv₀, hz, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, h]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul]
  congr 1
  simp only [smul_add, smul_smul, neg_mul, hz2, neg_neg, one_smul]
  module

lemma cliff_rot (p : Pauli n) (z : ℂ) (hz : star z = -z) (hz2 : z * z = -1) :
    IsClifford (rot p z) := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      ← Matrix.mul_one (rot p z), Matrix.conjTranspose_mul, Matrix.conjTranspose_one, Matrix.one_mul, rotate p z hz hz2,
      Matrix.one_mul, Matrix.mul_one, pauliMatrix_mul_self]
    module
  intro a
  have hh := conjugate p a
  have h : pauliMatrix p * pauliMatrix a = phase p a • (pauliMatrix a * pauliMatrix p) := by
    rw [← Matrix.smul_mul, ← hh, Matrix.mul_assoc _ (pauliMatrix p) (pauliMatrix p),
      pauliMatrix_mul_self, Matrix.mul_one]
  rw [rotate p z hz hz2, hh, h]
  rcases phase_sign p a with hs | hs
  · refine ⟨a, 1, ?_⟩
    rw [hs]
    module
  · refine ⟨fun j => mulLabel (a j) (p j), -z * ∏ j, mulPhase (a j) (p j), ?_⟩
    rw [hs, pauliMatrix_mul]
    module

end StabilizerMoment

namespace StabilizerMoment
open LindbladTolerant.Testing.PL
variable {n : ℕ}

lemma avg_add (F G : Stab n → ℂ) :
    avg n (fun x => F x + G x) = avg n F + avg n G := map_add (avg n) F G

lemma avg_sub (F G : Stab n → ℂ) :
    avg n (fun x => F x - G x) = avg n F - avg n G := map_sub (avg n) F G

lemma avg_mul (c : ℂ) (F : Stab n → ℂ) :
    avg n (fun x => c * F x) = c * avg n F := map_smul (avg n) c F

lemma avg_sum {ι : Type} [Fintype ι] (F : ι → Stab n → ℂ) :
    avg n (fun x => ∑ i, F i x) = ∑ i, avg n (F i) := by
  rw [← map_sum]
  exact congrArg _ (funext fun _ => (Finset.sum_apply _ _ _).symm)

lemma avg_rotate (p : Pauli n) (z : ℂ) (hz : star z = -z) (hz2 : z * z = -1)
    (F : Op (Qubits n) → ℂ) (k : ℕ) (hf : ∀ (a : ℂ) X, F (a • X) = a^k * F X) :
    avg n (fun φ => F (φ.val + z • (pauliMatrix p * φ.val))) =
    avg n (fun φ => F (φ.val + z • (φ.val * pauliMatrix p))) := by
  have h := avg_action (cliff_rot p z hz hz2) F
  simp only [rot, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, hf, avg_mul] at h
  exact mul_left_cancel₀ (pow_ne_zero k (inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne' : (Real.sqrt 2 : ℂ) ≠ 0))) h

lemma transfer (F : Op (Qubits n) → ℂ) (k : ℕ) (hf : ∀ (a : ℂ) X, F (a • X) = a^k * F X)
    (D : Op (Qubits n) → Op (Qubits n) → ℂ)
    (hadd : ∀ X Y Z, D X (Y + Z) = D X Y + D X Z)
    (hsmul : ∀ X (a : ℂ) Y, D X (a • Y) = a * D X Y)
    (b : ℂ)
    (hr : ∀ X Y, F (X + Complex.I • Y) - F (X + (-Complex.I) • Y) =
      (2 * Complex.I) * D X Y + b * F Y)
    (A : Op (Qubits n)) :
    avg n (fun φ => D φ.val (A * φ.val)) = avg n (fun φ => D φ.val (φ.val * A)) := by
  have hp (p : Pauli n) :
      avg n (fun φ => D φ.val (pauliMatrix p * φ.val)) =
      avg n (fun φ => D φ.val (φ.val * pauliMatrix p)) := by
    have h := congrArg₂ (· - ·) (avg_rotate p Complex.I (by simp) (by simp) F k hf)
      (avg_rotate p (-Complex.I) (by simp) (by simp) F k hf)
    rw [← avg_sub, ← avg_sub] at h
    simp only [hr, avg_add, avg_mul, avg_action (cliff_pauli p) F] at h
    exact mul_left_cancel₀ (by simp : (2 : ℂ) * Complex.I ≠ 0) (add_right_cancel h)
  have hs (X : Op (Qubits n)) (f : Pauli n → Op (Qubits n)) :
      D X (∑ p, f p) = ∑ p, D X (f p) := by
    let L : Op (Qubits n) →ₗ[ℂ] ℂ := ⟨⟨D X, hadd X⟩, hsmul X⟩
    exact map_sum L f _
  rw [pauli_expansion A]
  simp only [Matrix.sum_mul, Matrix.mul_sum, hs, Matrix.smul_mul, Matrix.mul_smul,
    hsmul, avg_sum, avg_mul, hp]

end StabilizerMoment

namespace StabilizerMoment
open LindbladTolerant.Testing.PL
variable {n : ℕ}

lemma first_transfer (i j : Qubits n) (A : Op (Qubits n)) :
    avg n (fun φ => (A * φ.val) i j) = avg n (fun φ => (φ.val * A) i j) := by
  apply transfer (fun X => X i j) 1 (by intros; simp)
    (fun _ Y => Y i j) (by intros; simp) (by intros; simp) 0 _ A
  intros
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma second_transfer (i j k l : Qubits n) (A : Op (Qubits n)) :
    avg n (fun φ => (A * φ.val) i j * φ.val k l + φ.val i j * (A * φ.val) k l) =
    avg n (fun φ => (φ.val * A) i j * φ.val k l + φ.val i j * (φ.val * A) k l) := by
  apply transfer (fun X => X i j * X k l) 2 (by intros; simp; ring)
    (fun X Y => Y i j * X k l + X i j * Y k l) (by intros; simp; ring)
    (by intros; simp; ring) 0 _ A
  intros
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma single_left (X : Op (Qubits n)) (a b i j : Qubits n) :
    (Matrix.single a b (1:ℂ) * X) i j = if i = a then X b j else 0 := by
  by_cases h : i = a
  · subst i; simp [Matrix.mul_apply, Matrix.single_apply]
  · simp [Matrix.mul_apply, h, Ne.symm h]

lemma single_right (X : Op (Qubits n)) (a b i j : Qubits n) :
    (X * Matrix.single a b (1:ℂ)) i j = (if b = j then (1:ℂ) else 0) * X i a := by
  by_cases h : b = j
  · subst j; simp [Matrix.mul_apply, Matrix.single_apply]
  · simp [Matrix.mul_apply, h]

lemma rank_one (φ : Stab n) :
    ∃ u : Qubits n → ℂ, ∀ k l, φ.val k l = u k * star (u l) := by
  obtain ⟨U, _, hu⟩ := φ.property
  let a : Qubits n := fun _ => false
  refine ⟨fun k => U k a, fun k l => ?_⟩
  rw [hu]
  simp [zeroProj, outer, basisVec, Matrix.mul_apply, a, mul_ite, ite_mul]

lemma trace_one (φ : Stab n) : ∑ i, φ.val i i = 1 := by
  change φ.val.trace = 1
  obtain ⟨U,hU,hu⟩ := φ.property
  rw [hu, Matrix.trace_mul_cycle, unitL hU, Matrix.one_mul]
  simp [zeroProj, outer, basisVec, Matrix.trace, Matrix.diag]

lemma dimension (n : ℕ) : (Fintype.card (Qubits n) : ℂ) = 2^n := by
  exact_mod_cast card_qubits (n := n)

lemma exchange (φ : Stab n) (i j k l : Qubits n) :
    φ.val k j * φ.val i l = φ.val i j * φ.val k l := by
  obtain ⟨u,hu⟩ := rank_one φ
  simp only [hu]
  ring

def delta (i j : Qubits n) : ℂ := if i = j then 1 else 0

lemma single_right' (X : Op (Qubits n)) (a b i j : Qubits n) :
    (X * Matrix.single a b (1:ℂ)) i j = delta b j * X i a := single_right X a b i j

lemma mean₁ (i j : Qubits n) :
    (2:ℂ)^n * avg n (fun φ => φ.val i j) = delta i j := by
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Qubits n)) = _) (fun z _ => first_transfer z j (Matrix.single z i 1))
  rw [← avg_sum, ← avg_sum] at h
  simp only [single_left, single_right', if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, dimension, ← Finset.mul_sum, trace_one, mul_one, avg_mul] at h
  rw [h, show (fun _ : Stab n => delta i j) = (fun _ => delta i j * 1) by simp,
    avg_mul, avg_one, mul_one]

lemma idempotent (φ : Stab n) (j k : Qubits n) :
    ∑ i, φ.val i j * φ.val k i = φ.val k j := by
  simp_rw [exchange φ k j]
  rw [← Finset.mul_sum, trace_one, mul_one]

lemma mean₂ (i j k l : Qubits n) :
    ((2:ℂ)^n + 1) * avg n (fun φ => φ.val i j * φ.val k l) =
      delta i j * avg n (fun φ => φ.val k l) + delta i l * avg n (fun φ => φ.val k j) := by
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Qubits n)) = _) (fun z _ =>
    second_transfer z j k l (Matrix.single z i 1))
  rw [← avg_sum, ← avg_sum] at h
  simp only [single_left, single_right', if_true, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, dimension, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ] at h
  simp only [← Finset.sum_mul, ← Finset.mul_sum, trace_one, mul_one, exchange _ i j k l,
    mul_left_comm _ (delta _ _)] at h
  simp only [idempotent, avg_add, avg_mul] at h
  rw [add_mul, one_mul]
  exact h

end StabilizerMoment

namespace StabilizerMoment
open scoped ComplexOrder
variable {n : ℕ}

lemma scaled₂ (i j k l : Qubits n) :
    ((2:ℂ)^n * (2^n + 1)) * avg n (fun φ => φ.val i j * φ.val k l) =
      delta i j * delta k l + delta i l * delta k j := by
  rw [mul_assoc, mean₂, mul_add, mul_left_comm _ (delta i j), mean₁,
    mul_left_comm _ (delta i l), mean₁]

end StabilizerMoment
open StabilizerMoment

open scoped ComplexOrder
namespace ProcessShadow
open LindbladTolerant.Testing.PL
variable {n : ℕ}

def mirror : Super (Qubits n) (Qubits n) →+* Super (Qubits n) (Qubits n) where
  toFun g := fun x y => star (g x.swap y.swap)
  map_one' := by
    ext x y
    simp [Matrix.one_apply]
  map_mul' g h := by
    ext x y
    simp only [Matrix.mul_apply, star_sum, star_mul']
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun i => by simp)
  map_zero' := by ext; simp
  map_add' g h := by ext; exact star_add _ _

lemma mirror_apply (g : Super (Qubits n) (Qubits n)) (i j : Qubits n × Qubits n) :
    mirror g i j = star (g i.swap j.swap) := rfl

lemma mirror_smul (z : ℂ) (g : Super (Qubits n) (Qubits n)) :
    mirror (z • g) = star z • (mirror g) := by
  ext
  simp only [mirror_apply, Matrix.smul_apply, smul_eq_mul, star_mul']

lemma mirror_lr (A B : Op (Qubits n)) :
    mirror (leftRight A B) = leftRight Bᴴ Aᴴ := by
  ext
  simp [mirror_apply, leftRight, mul_comm]

lemma mirror_gen (c : Coeffs n) (hc : IsLindbladCoeffs c) : mirror (gen c) = gen c := by
  simp only [gen, map_add, map_sum, mirror_smul, map_sub, mirror_lr, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, (pauliMatrix_isHermitian _).eq]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_sub (leftRight (pauliMatrix i) 1) (leftRight 1 (pauliMatrix i)),
      smul_neg, ← neg_smul]
    simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hg : star (c.γ j i) = c.γ i j :=
      hc.isHermitian.apply ⟨i, (Finset.mem_filter.mp hi).2⟩ ⟨j, (Finset.mem_filter.mp hj).2⟩
    rw [hg, star_div₀, star_one, star_ofNat, add_comm]

open scoped Matrix.Norms.Operator in
lemma mirror_evol (c : Coeffs n) (hc : IsLindbladCoeffs c) (t : ℝ) :
    mirror (evolution (gen c) t) = evolution (gen c) t := by
  have hm : Continuous (mirror (n:=n)) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun g : Super (Qubits n) (Qubits n) => star (g i.swap j.swap))
    fun_prop
  have he := NormedSpace.map_exp mirror hm ((t:ℂ) • gen c)
  rw [mirror_smul, mirror_gen c hc, Complex.star_def, Complex.conj_ofReal] at he
  exact he

lemma hermitian (φ : Stab n) : φ.valᴴ = φ.val := by
  obtain ⟨u,h⟩ := rank_one φ
  ext i j
  rw [Matrix.conjTranspose_apply, h, h, star_mul', star_star, mul_comm]

lemma hermitian_apply (g : Super (Qubits n) (Qubits n)) (hg : mirror g = g) (φ : Stab n) :
    (applySuper g φ.val)ᴴ = applySuper g φ.val := by
  ext i j
  simp only [Matrix.conjTranspose_apply, applySuper, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have h : star (g (j,i) (a,b)) = g (i,j) (b,a) := by
    exact congrArg (fun A => A (i,j) (b,a)) hg
  have h' : star (φ.val a b) = φ.val b a := by
    exact congrArg (fun A => A b a) (hermitian φ)
  rw [h, h']

lemma real_trace (c : Coeffs n) (hc : IsLindbladCoeffs c) (t : ℝ) (ψ φ : Stab n) :
    (((applySuper (evolution (gen c) t) ψ.val * φ.val).trace.re : ℝ) : ℂ) =
      (applySuper (evolution (gen c) t) ψ.val * φ.val).trace := by
  have he : star (applySuper (evolution (gen c) t) ψ.val * φ.val).trace =
      (applySuper (evolution (gen c) t) ψ.val * φ.val).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hermitian,
      hermitian_apply _ (mirror_evol c hc t), Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_re.mp he

lemma corr (i j k l : Qubits n) :
    (2:ℂ)^n * avg n (fun φ => φ.val i j * shadowS φ.val k l) = delta i l * delta k j := by
  have he (φ : Stab n) : φ.val i j * shadowS φ.val k l =
      ((2:ℂ)^n+1) * (φ.val i j * φ.val k l) - delta k l * φ.val i j := by
    simp only [shadowS, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, delta]
    ring
  simp only [he, avg_sub, avg_mul]
  rw [mul_sub, ← mul_assoc, scaled₂, mul_left_comm _ (delta k l), mean₁]
  ring

lemma corr_est (X : Op (Qubits n)) (k l : Qubits n) :
    (2:ℂ)^n * avg n (fun φ => (X * φ.val).trace * shadowS φ.val k l) = X k l := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul,
    mul_assoc, avg_sum, avg_mul, Finset.mul_sum, mul_left_comm ((2:ℂ)^n) (X _ _), corr]
  simp [delta, mul_ite]

lemma corr_channel (g : Super (Qubits n) (Qubits n)) (i j k l : Qubits n) :
    (2:ℂ)^n * avg n (fun ψ => applySuper g ψ.val k l * shadowS ψ.valᵀ i j) =
      g (k,l) (i,j) := by
  have h (ψ : Stab n) : shadowS ψ.valᵀ i j = shadowS ψ.val j i := by
    simp [shadowS, Matrix.one_apply, eq_comm]
  simp only [h, applySuper, Finset.sum_mul,
    mul_assoc, avg_sum, avg_mul, Finset.mul_sum, mul_left_comm ((2:ℂ)^n) (g _ _), corr]
  simp [delta, mul_ite]

local instance stab_type' (n : ℕ) : Fintype (Stab n) := (stab_finite n).fintype

lemma expectation (c : Coeffs n) (hc : IsLindbladCoeffs c) (t : ℝ)
    {ι : Type} (F : Op (Qubits n) → Op (Qubits n) → Op ι) (x y : ι) :
    shadowExpect c t F x y =
      avg n (fun ψ => (2:ℂ)^n * avg n (fun φ =>
        (applySuper (evolution (gen c) t) ψ.val * φ.val).trace * F ψ.val φ.val x y)) := by
  simp only [shadowExpect, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype,
    Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, shadowWeight, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat, real_trace c hc, avg, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma conditional (X : Op (Qubits n)) (ψ : Stab n) (i j k l : Qubits n) :
    (2:ℂ)^n * avg n (fun φ =>
      (X * φ.val).trace * snapshot ψ.val φ.val (i,k) (j,l)) = X k l * shadowS ψ.valᵀ i j := by
  have h (φ : Stab n) :
      (X * φ.val).trace * snapshot ψ.val φ.val (i,k) (j,l) =
      shadowS ψ.valᵀ i j * ((X * φ.val).trace * shadowS φ.val k l) :=
    mul_left_comm _ _ _
  simp only [h, avg_mul]
  rw [mul_left_comm, corr_est, mul_comm]

end ProcessShadow
open ProcessShadow

-- Hermiticity preservation suffices for the identity at all real times.
set_option linter.unusedVariables false in
theorem solution {n : ℕ} (c : Coeffs n) (hc : IsLindbladCoeffs c) (t : ℝ) (ht : 0 ≤ t) :
    shadowExpect c t (fun ψ φ => snapshot ψ φ) = choiJ (evolution (gen c) t) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [expectation c hc]
  simp only [conditional]
  exact (eq_div_iff (by positivity : (2:ℂ)^n ≠ 0)).mpr
    ((mul_comm _ _).trans (corr_channel _ i j k l))
