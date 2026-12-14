-- Prove2me | solution 1 for GaussRepeaterNoGo.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:43:56.04448+00:00
-- url     : https://prove2.me/submissions/fd735c43-7560-44bb-a8b0-04fafd94ab62

import Mathlib
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_4a.hex_09.Def_GaussRepeaterNoGo_FracExt
import Definitions.hex_06.hex_7c.Def_GaussRepeaterNoGo_LinkSetup
import Theorems.hex_91.hex_ec.Thm_GaussRepeaterNoGo_lemma_3

open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open GaussEITomo (IsValidCov)
set_option maxHeartbeats 1200000
open scoped Matrix ComplexConjugate ComplexOrder
open Matrix
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)
open GaussEITomo (IsValidCov Omega)

namespace GaussRepeaterNoGo

private theorem repeater_cplx_mul {m n o : Type} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n o ℝ) :
    cplx (A * B) = cplx A * cplx B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem repeater_cplx_apply {m n : Type} (X : Matrix m n ℝ) (i : m) (j : n) :
    cplx X i j = (X i j : ℂ) := rfl

private theorem repeater_vacuum (B : Type) [Fintype B] [DecidableEq B] :
    IsValidCov (1 : OscillatorCovariance B) := by
  let L : Matrix (B × Fin 2) B ℂ := fun a b =>
    if a.1 = b then if a.2 = 0 then 1 else -Complex.I else 0
  have hL : L * Lᴴ = (1 : Matrix (B × Fin 2) (B × Fin 2) ℂ) + Complex.I • cplx (Omega B) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    rw [Matrix.mul_apply]
    have he (b' : B) : L (a,i) b' * Lᴴ b' (b,j) =
      if a = b' then L (a,i) a * Lᴴ a (b,j) else 0 := by
      by_cases h : a = b'
      · subst b'
        simp
      · simp [L, h]
    rw [show (∑ b', L (a,i) b' * Lᴴ b' (b,j)) =
        ∑ b' : B, (if a = b' then L (a,i) a * Lᴴ a (b,j) else 0) from
        Finset.sum_congr rfl (fun b' _ => he b')]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ a), Matrix.conjTranspose_apply]
    by_cases h : a = b
    · subst b
      have hidx : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases hidx i with rfl | rfl <;> rcases hidx j with rfl | rfl <;>
        simp [L, Omega, repeater_cplx_apply, Matrix.one_apply, Complex.star_def, Complex.I_mul_I]
    · simp only [L, h, Ne.symm h, Prod.fst, Prod.snd, ite_false, ite_true, if_true, star_zero, mul_zero,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Omega, repeater_cplx_apply,
        Complex.ofReal_zero, smul_zero, add_zero, Prod.ext_iff, false_and]
  refine ⟨transpose_one, ?_⟩
  have hcoe : (1 : OscillatorCovariance B).map (fun x : ℝ => (x : ℂ)) =
      (1 : Matrix (B × Fin 2) (B × Fin 2) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  change ((1 : OscillatorCovariance B).map _ + Complex.I • cplx (Omega B)).PosSemidef
  rw [hcoe, ← hL]
  exact Matrix.posSemidef_self_mul_conjTranspose L

private theorem repeater_mix_cov {B : Type} [Fintype B] [DecidableEq B]
    (Δ : OscillatorCovariance B) (hΔ : IsValidCov Δ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    IsValidCov (a • Δ + b • (1 : OscillatorCovariance B)) := by
  obtain ⟨ht, hp⟩ := hΔ
  have h0 := (repeater_vacuum B).2
  refine ⟨by simp [ht], ?_⟩
  change (cplx (a • Δ + b • (1 : OscillatorCovariance B)) +
    Complex.I • cplx (Omega B)).PosSemidef
  convert (hp.smul ha).add (h0.smul hb) using 1
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, repeater_cplx_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul, Matrix.map_apply]
  have hsc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hs
  linear_combination -(Complex.I * (↑(Omega B i j) : ℂ)) * hsc

private theorem repeater_dsum_lift_diagonal {A B : Type} [DecidableEq A] [DecidableEq B]
    (g : ℝ) :
    cplx (liftB (g • (1 : Matrix (B × Fin 2) (B × Fin 2) ℝ)) :
      Matrix ((A ⊕ B) × Fin 2) ((A ⊕ B) × Fin 2) ℝ) =
    diagonal (fun a => if a.1.isLeft then (1 : ℂ) else (g : ℂ)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rcases a with a | a <;> rcases b with b | b <;>
    simp [liftB, dsum, repeater_cplx_apply, Matrix.diagonal_apply, Matrix.one_apply, apply_ite,
      Prod.ext_iff, mul_ite] <;> split_ifs <;> simp_all

end GaussRepeaterNoGo

open scoped Matrix MatrixOrder ComplexOrder
open Matrix
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)
open GaussEITomo (IsValidCov IsSymplectic Omega)

namespace GaussRepeaterNoGo

private theorem repeater_dsum_mul {K : Type} [Semiring K] {A B : Type} [Fintype A] [Fintype B]
    (P Q : Matrix (A × Fin 2) (A × Fin 2) K) (R S : Matrix (B × Fin 2) (B × Fin 2) K) :
    dsum P R * dsum Q S = dsum (P*Q) (R*S) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, dsum]

private theorem repeater_dsum_transpose {K : Type} [Zero K] {A B : Type}
    (P : Matrix (A × Fin 2) (A × Fin 2) K) (Q : Matrix (B × Fin 2) (B × Fin 2) K) :
    (dsum P Q).transpose = dsum P.transpose Q.transpose := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> rfl

private theorem repeater_dsum_one {K : Type} [Zero K] [One K] {A B : Type}
    [DecidableEq A] [DecidableEq B] :
    dsum (1 : Matrix (A × Fin 2) (A × Fin 2) K) (1 : Matrix (B × Fin 2) (B × Fin 2) K) = 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [dsum, Matrix.one_apply, Prod.ext_iff]

private theorem repeater_omega_dsum {A B : Type} [DecidableEq A] [DecidableEq B] :
    Omega (A ⊕ B) = dsum (Omega A) (Omega B) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [Omega, dsum]

private theorem repeater_omega_skew {B : Type} [DecidableEq B] :
    (Omega B).transpose = -Omega B := by
  ext ⟨i,k⟩ ⟨j,l⟩
  have hidx : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases hidx k with rfl | rfl <;> rcases hidx l with rfl | rfl <;>
    by_cases h : i = j <;> simp [Omega, h, eq_comm]

private theorem repeater_omega_sq {B : Type} [Fintype B] [DecidableEq B] :
    Omega B * Omega B = -1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_apply]
  have hidx : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases hidx k with rfl | rfl <;> rcases hidx l with rfl | rfl <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Omega, Matrix.one_apply, Prod.ext_iff,
      ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq] <;> split_ifs <;> simp_all

private theorem repeater_posValid {I : Type} [Fintype I] [DecidableEq I]
    (V : OscillatorCovariance I) (hV : (cplx V - Complex.I • cplx (Omega I)).PosSemidef) :
    IsValidCov V := by
  have hHerm := hV.isHermitian
  have hVt : V.transpose = V := by
    ext i j
    have h := congrArg (fun M : Matrix (I × Fin 2) (I × Fin 2) ℂ => (M i j).re) hHerm
    simpa [Matrix.conjTranspose_apply, Complex.star_def, repeater_cplx_apply, Complex.mul_re] using h
  refine ⟨hVt, ?_⟩
  have h := hV.transpose
  have he : (cplx V - Complex.I • cplx (Omega I)).transpose =
      cplx V + Complex.I • cplx (Omega I) := by
    ext i j
    have h1 := congrArg (fun T : OscillatorCovariance I => T i j) hVt
    have h2 := congrArg (fun T : OscillatorCovariance I => T i j) (repeater_omega_skew (B := I))
    change V j i = V i j at h1
    change Omega I j i = -Omega I i j at h2
    simp [repeater_cplx_apply, h1, h2]
  rw [he] at h
  exact h

private theorem repeater_cplx_neg {m n : Type} (V : Matrix m n ℝ) :
    cplx (-V) = -cplx V := by
  ext i j
  simp [repeater_cplx_apply]

private theorem repeater_cplx_transpose {m n : Type} (V : Matrix m n ℝ) :
    cplx V.transpose = (cplx V)ᴴ := by
  ext i j
  simp [repeater_cplx_apply, Matrix.conjTranspose_apply, Complex.star_def]

private theorem repeater_cplx_one {m : Type} [DecidableEq m] :
    cplx (1 : Matrix m m ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [repeater_cplx_apply, Matrix.one_apply, h]

private theorem repeater_cplx_dsum {A B : Type}
    (P : Matrix (A × Fin 2) (A × Fin 2) ℝ) (Q : Matrix (B × Fin 2) (B × Fin 2) ℝ) :
    cplx (dsum P Q) = dsum (cplx P) (cplx Q) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [dsum, repeater_cplx_apply]

private theorem repeater_cplx_scale {m n : Type} (c : ℝ) (V : Matrix m n ℝ) :
    cplx (c • V) = (c : ℂ) • cplx V := by
  ext i j
  simp [repeater_cplx_apply]

private theorem repeater_cplx_sub {m n : Type} (P Q : Matrix m n ℝ) :
    cplx (P-Q) = cplx P - cplx Q := by
  ext i j
  simp [repeater_cplx_apply]

private theorem repeater_dsum_pos {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (Q : Matrix (B × Fin 2) (B × Fin 2) ℂ) (hQ : Q.PosSemidef) :
    (dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℂ) Q).PosSemidef := by
  let J : Matrix ((A ⊕ B) × Fin 2) (B × Fin 2) ℂ := fun i j =>
    match i.1 with
    | .inl _ => 0
    | .inr b => (1 : Matrix (B × Fin 2) (B × Fin 2) ℂ) (b,i.2) j
  have hin (i : (A ⊕ B) × Fin 2) (j : B × Fin 2) :
      (J * Q) i j = match i.1 with | .inl _ => 0 | .inr b => Q (b,i.2) j := by
    obtain ⟨i,k⟩ := i
    rw [Matrix.mul_apply]
    rcases i <;> simp [J, Matrix.one_apply, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have h := hQ.mul_mul_conjTranspose_same J
  convert h using 1
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_apply]
  simp only [hin, Matrix.conjTranspose_apply]
  rcases i <;> rcases j <;>
    simp [J, dsum, Matrix.one_apply, mul_ite, apply_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

end GaussRepeaterNoGo


open Matrix
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open GaussEITomo (Omega IsValidCov)

namespace GaussRepeaterNoGo

private theorem finitePsdSum {I S : Type} [Fintype S] (f : I → Matrix S S ℂ)
    (s : Finset I) (h : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix S S ℂ).PosSemidef)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem mixCovariance {B I : Type} [Fintype B] [DecidableEq B] [Fintype I]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (Δ : I → OscillatorCovariance B) (hΔ : ∀ i, IsValidCov (Δ i)) :
    IsValidCov (∑ i, p i • Δ i) := by
  classical
  constructor
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro a _
    have he := congrArg (fun M : OscillatorCovariance B => M i j) (hΔ a).1
    change Δ a j i = Δ a i j at he
    rw [he]
  · let A := fun i => p i • (cplx (Δ i) + Complex.I • cplx (Omega B))
    have ha : (∑ i, A i).PosSemidef := finitePsdSum A Finset.univ (fun i _ => (hΔ i).2.smul (hp i))
    change (cplx (∑ i, p i • Δ i) + Complex.I • cplx (Omega B)).PosSemidef
    have hh : (∑ i, A i) = cplx (∑ i, p i • Δ i) + Complex.I • cplx (Omega B) := by
      ext a b
      have ht' : (∑ i, (p i : ℂ)) = 1 := by exact_mod_cast ht
      simp only [A, Matrix.sum_apply, Matrix.smul_apply, repeater_cplx_apply, Matrix.add_apply,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
        mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht', one_mul]
    exact hh ▸ ha

private theorem validEndpointMixture {A B I : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I]
    (V : OscillatorCovariance (A ⊕ B)) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1 - η)
    (Δ : I → OscillatorCovariance B) (hΔ : ∀ i, IsValidCov (Δ i))
    (hV : (cplx V - dsum (Complex.I • cplx (Omega A))
      (cplx (∑ i, p i • Δ i) + (Complex.I * (η : ℂ)) • cplx (Omega B))).PosSemidef) :
    FracExt V η := by
  by_cases hη : η = 1
  · have hp0 (i : I) : p i = 0 := by
      have hh := Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ i)
      rw [ht, hη, sub_self] at hh
      exact le_antisymm hh (hp i)
    refine ⟨hη0, hη1, 1, repeater_vacuum _, ?_⟩
    simpa [hp0, hη, show cplx (0 : OscillatorCovariance B) = 0 by
      ext a b; simp [repeater_cplx_apply]] using hV
  · have hd : 0 < 1 - η := sub_pos.mpr (lt_of_le_of_ne hη1 hη)
    let q (i : I) := (1 - η)⁻¹ * p i
    have hq (i : I) : 0 ≤ q i := mul_nonneg (inv_nonneg.mpr hd.le) (hp i)
    have hqt : ∑ i, q i = 1 := by
      simp only [q, ← Finset.mul_sum, ht]
      exact inv_mul_cancel₀ hd.ne'
    let W := ∑ i, q i • Δ i
    refine ⟨hη0, hη1, W, mixCovariance q hq hqt Δ hΔ, ?_⟩
    have hEq : (((1 - η : ℝ) : ℂ) • cplx W) = cplx (∑ i, p i • Δ i) := by
      rw [← repeater_cplx_scale]
      congr 1
      change (1 - η) • (∑ i, q i • Δ i) = _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul]
      congr 1
      rw [show q i = (1 - η)⁻¹ * p i from rfl, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    rw [hEq]
    exact hV

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

private noncomputable def cutMatrix {s : ℕ} {O : Type} [DecidableEq O]
    (own : O → Fin (s + 1)) (r : Fin s) (Δ : OscillatorCovariance O) :
    Matrix (O × Fin 2) (O × Fin 2) ℂ :=
  fun a b =>
    if (own a.1).val ≤ r.val then
      if (own b.1).val ≤ r.val then Complex.I * cplx (Omega O) a b else 0
    else if (own b.1).val ≤ r.val then 0 else cplx Δ a b

private theorem covarianceSubset {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (f : J → I) (hf : Function.Injective f)
    (V : OscillatorCovariance I) (hV : IsValidCov V) :
    IsValidCov (V.submatrix (fun q => (f q.1,q.2)) (fun q => (f q.1,q.2))) := by
  let g : J × Fin 2 → I × Fin 2 := fun q => (f q.1,q.2)
  have he : (Omega I).submatrix g g = Omega J := by
    ext ⟨a,i⟩ ⟨b,j⟩
    have hab : f a = f b ↔ a = b := hf.eq_iff
    simp [g, Omega, hab]
  refine ⟨by simp [Matrix.transpose_submatrix, hV.1], ?_⟩
  have h := hV.2.submatrix g
  change (cplx (V.submatrix g g) + Complex.I • cplx (Omega J)).PosSemidef
  change (cplx (V.submatrix g g) + Complex.I • cplx ((Omega I).submatrix g g)).PosSemidef at h
  rwa [he] at h

private theorem fractionFromCuts {s : ℕ} (hs : 1 ≤ s)
    {O : Type} [Fintype O] [DecidableEq O] (own : O → Fin (s + 1))
    (W : OscillatorCovariance O)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (p : Fin s → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1 - η)
    (Δ : Fin s → OscillatorCovariance O) (hΔ : ∀ i, IsValidCov (Δ i))
    (hW : (cplx W - (η • (Complex.I • cplx (Omega O)) +
      ∑ i, p i • cutMatrix own i (Δ i))).PosSemidef) :
    FracExt (nodePairQCM own 0 (Fin.last s) W) η := by
  classical
  let A := {m : O // own m = 0}
  let B := {m : O // own m = Fin.last s}
  let f : (A ⊕ B) × Fin 2 → O × Fin 2 := fun q => (Sum.elim Subtype.val Subtype.val q.1,q.2)
  let d (r : Fin s) : OscillatorCovariance B :=
    (Δ r).submatrix (fun q => (q.1.val,q.2)) (fun q => (q.1.val,q.2))
  apply validEndpointMixture _ η hη0 hη1 p hp ht d
    (fun i => covarianceSubset Subtype.val Subtype.val_injective _ (hΔ i))
  have hΩ : (cplx (Omega O)).submatrix f f =
      dsum (cplx (Omega A)) (cplx (Omega B)) := by
    ext ⟨m,i⟩ ⟨n,j⟩
    rcases m with m | m <;> rcases n with n | n
    · simp [f, dsum, Omega, repeater_cplx_apply, Subtype.coe_inj]
    · have hn : m.val ≠ n.val := by
        intro h
        have he := congrArg own h
        rw [m.property,n.property] at he
        have hv := congrArg Fin.val he
        simp at hv
        omega
      simp [f, dsum, Omega, repeater_cplx_apply, hn]
    · have hn : m.val ≠ n.val := by
        intro h
        have he := congrArg own h
        rw [m.property,n.property] at he
        have hv := congrArg Fin.val he
        simp at hv
        omega
      simp [f, dsum, Omega, repeater_cplx_apply, hn]
    · simp [f, dsum, Omega, repeater_cplx_apply, Subtype.coe_inj]
  have hcut (r : Fin s) : (cutMatrix own r (Δ r)).submatrix f f =
      dsum (Complex.I • cplx (Omega A)) (cplx (d r)) := by
    ext ⟨m,i⟩ ⟨n,j⟩
    have hr : ¬ s ≤ r.val := Nat.not_le_of_gt r.isLt
    rcases m with m | m <;> rcases n with n | n <;>
      simp [f, d, cutMatrix, dsum, Omega, repeater_cplx_apply, Subtype.coe_inj,
        m.property, n.property, hr, show (0 : Fin (s+1)).val = 0 by simp]
  have h := hW.submatrix f
  have he : (η • (Complex.I • cplx (Omega O)) +
      ∑ i, p i • cutMatrix own i (Δ i)).submatrix f f =
      dsum (Complex.I • cplx (Omega A))
        (cplx (∑ i, p i • d i) + (Complex.I * (η : ℂ)) • cplx (Omega B)) := by
    have Wcongr (i j : (A ⊕ B) × Fin 2) :
        cplx (Omega O) (f i) (f j) = dsum (cplx (Omega A)) (cplx (Omega B)) i j :=
      congrFun (congrFun hΩ i) j
    have Ccongr (r : Fin s) (i j : (A ⊕ B) × Fin 2) :
        cutMatrix own r (Δ r) (f i) (f j) =
            dsum (Complex.I • cplx (Omega A)) (cplx (d r)) i j :=
      congrFun (congrFun (hcut r) i) j
    have htC : ∑ i, (p i : ℂ) = (1 : ℂ) - (η : ℂ) := by exact_mod_cast ht
    ext ⟨m,i⟩ ⟨n,j⟩
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Wcongr, Ccongr, Complex.real_smul, smul_eq_mul]
    rcases m with m | m <;> rcases n with n | n
    · simp only [dsum, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul, htC]
      ring
    · simp [dsum]
    · simp [dsum]
    · simp [dsum, repeater_cplx_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.ofReal_sum, Complex.real_smul, mul_comm, mul_left_comm]
      ring
  change (cplx (nodePairQCM own 0 (Fin.last s) W) -
    (η • (Complex.I • cplx (Omega O)) + ∑ i, p i • cutMatrix own i (Δ i)).submatrix f f).PosSemidef at h
  rwa [he] at h

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

private def extendTrans {s : ℕ} (γ : Fin s → ℝ) (k : ℕ) : ℝ :=
  if h : k < s then γ ⟨k,h⟩ else 1

private def prefTrans {s : ℕ} (γ : Fin s → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, extendTrans γ i

private def cutWeight {s : ℕ} (γ : Fin s → ℝ) (i : Fin s) : ℝ :=
  prefTrans γ i.val - prefTrans γ (i.val + 1)

private theorem extendTrans_unit {s : ℕ} {γ : Fin s → ℝ}
    (hg : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1) (k : ℕ) :
    0 ≤ extendTrans γ k ∧ extendTrans γ k ≤ 1 := by
  unfold extendTrans
  split
  next h => exact hg ⟨k, h⟩
  next => norm_num

private theorem prefTrans_nonneg {s : ℕ} {γ : Fin s → ℝ}
    (hg : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1) (k : ℕ) :
    0 ≤ prefTrans γ k :=
  Finset.prod_nonneg (fun i _ => (extendTrans_unit hg i).1)

private theorem prefTrans_step {s : ℕ} (γ : Fin s → ℝ) (i : Fin s) :
    prefTrans γ (i.val + 1) = prefTrans γ i.val * γ i := by
  rw [prefTrans, Finset.prod_range_succ]
  simp [extendTrans, i.isLt, prefTrans]

private theorem cutWeight_nonneg {s : ℕ} {γ : Fin s → ℝ}
    (hg : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1) (i : Fin s) :
    0 ≤ cutWeight γ i := by
  rw [cutWeight, prefTrans_step]
  exact sub_nonneg.mpr (mul_le_of_le_one_right (prefTrans_nonneg hg _) (hg i).2)

private theorem prefTrans_all {s : ℕ} (γ : Fin s → ℝ) :
    prefTrans γ s = ∏ i, γ i := by
  rw [prefTrans, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl (fun i _ => by simp [extendTrans, i.isLt])

private theorem cutWeight_before {s : ℕ} (γ : Fin s → ℝ) {k : ℕ} (hk : k ≤ s) :
    (∑ i : Fin s, if i.val < k then cutWeight γ i else 0) = 1 - prefTrans γ k := by
  let a := fun i : ℕ => if i < k then prefTrans γ i - prefTrans γ (i+1) else 0
  change (∑ i : Fin s, a i.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  have hsum : (∑ i ∈ Finset.range k, a i) = ∑ i ∈ Finset.range s, a i := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr hk)
    intro i _ hi
    simp only [Finset.mem_range] at hi
    simp [a, hi]
  rw [← hsum]
  have hh : (∑ i ∈ Finset.range k, a i) =
      ∑ i ∈ Finset.range k, (prefTrans γ i - prefTrans γ (i+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [a, Finset.mem_range.mp hi]
  rw [hh, Finset.sum_range_sub']
  simp [prefTrans]

private theorem cutWeight_all {s : ℕ} (γ : Fin s → ℝ) :
    (∑ i, cutWeight γ i) = 1 - ∏ i, γ i := by
  have h := cutWeight_before γ (k := s) (le_refl s)
  simp only [Fin.is_lt, if_true, prefTrans_all] at h
  exact h

private theorem cutWeight_after {s : ℕ} (γ : Fin s → ℝ) (i : Fin s) :
    (∏ j, γ j) + (∑ j : Fin s, if i.val < j.val then cutWeight γ j else 0) =
      prefTrans γ i.val * γ i := by
  have h := cutWeight_before γ (k := i.val+1) i.isLt
  have hB : (∑ j : Fin s, if j.val < i.val+1 then cutWeight γ j else 0) +
      (∑ j : Fin s, if i.val < j.val then cutWeight γ j else 0) = ∑ j, cutWeight γ j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j.val ≤ i.val
    · simp [show j.val < i.val+1 by omega, show ¬ i.val < j.val by omega]
    · simp [show ¬ j.val < i.val+1 by omega, show i.val < j.val by omega]
  rw [h, cutWeight_all γ, prefTrans_step] at hB
  linarith

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

private theorem psdDsum {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × Fin 2) (A × Fin 2) ℂ) (V : Matrix (B × Fin 2) (B × Fin 2) ℂ)
    (hU : U.PosSemidef) (hV : V.PosSemidef) : (dsum U V).PosSemidef := by
  have h0 := repeater_dsum_pos (A := B) U hU
  have h0' := h0.submatrix (fun a : (A ⊕ B) × Fin 2 => (Equiv.sumComm A B a.1,a.2))
  have he : (dsum (0 : Matrix (B × Fin 2) (B × Fin 2) ℂ) U).submatrix
      (fun a : (A ⊕ B) × Fin 2 => (Equiv.sumComm A B a.1,a.2))
      (fun a : (A ⊕ B) × Fin 2 => (Equiv.sumComm A B a.1,a.2)) =
      dsum U (0 : Matrix (B × Fin 2) (B × Fin 2) ℂ) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    rcases a <;> rcases b <;> rfl
  rw [he] at h0'
  have h1 := h0'.add (repeater_dsum_pos (A := A) V hV)
  convert h1 using 1
  ext ⟨a,i⟩ ⟨b,j⟩
  rcases a <;> rcases b <;> simp [dsum]

private theorem covarianceDsum {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : OscillatorCovariance A) (V : OscillatorCovariance B) (hU : IsValidCov U)
    (hV : IsValidCov V) : IsValidCov (dsum U V) := by
  refine ⟨by rw [repeater_dsum_transpose,hU.1,hV.1], ?_⟩
  change (cplx (dsum U V) + Complex.I • cplx (Omega (A ⊕ B))).PosSemidef
  have h := psdDsum _ _ hU.2 hV.2
  convert h using 1
  rw [repeater_cplx_dsum, repeater_omega_dsum, repeater_cplx_dsum]
  ext ⟨a,i⟩ ⟨b,j⟩
  rcases a <;> rcases b <;> simp [dsum, Matrix.smul_apply, smul_eq_mul, repeater_cplx_apply] <;> ring

private theorem psdSigma {L : Type} [Fintype L] [DecidableEq L]
    {I : L → Type} [∀ l, Fintype (I l)] [∀ l, DecidableEq (I l)]
    (M : ∀ l, Matrix (I l) (I l) ℂ) (h : ∀ l, (M l).PosSemidef) :
    (Matrix.blockDiagonal' M).PosSemidef := by
  classical
  choose B hB using fun l => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h l).nonneg
  have he : Matrix.blockDiagonal' M = (Matrix.blockDiagonal' B)ᴴ * Matrix.blockDiagonal' B := by
    rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    congr 1
    funext l
    exact hB l
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private def linkAssemble {s : ℕ} {n m : Fin s → ℕ} {R : Type} [Zero R]
    (V : ∀ l, Matrix ((Fin (n l) ⊕ Fin (m l)) × Fin 2) ((Fin (n l) ⊕ Fin (m l)) × Fin 2) R) :
    Matrix ((LinkMode s n m) × Fin 2) ((LinkMode s n m) × Fin 2) R :=
  (Matrix.blockDiagonal' V).submatrix
    (fun a => ⟨a.1.1, (a.1.2,a.2)⟩) (fun a => ⟨a.1.1, (a.1.2,a.2)⟩)

private theorem linkAssemble_psd {s : ℕ} {n m : Fin s → ℕ}
    (M : ∀ l, Matrix ((Fin (n l) ⊕ Fin (m l)) × Fin 2) ((Fin (n l) ⊕ Fin (m l)) × Fin 2) ℂ)
    (h : ∀ l, (M l).PosSemidef) :
    (linkAssemble M).PosSemidef :=
  (psdSigma M h).submatrix _

private theorem linkAssemble_omega {s : ℕ} {n m : Fin s → ℕ} :
    Omega (LinkMode s n m) =
      linkAssemble (fun l => Omega (Fin (n l) ⊕ Fin (m l))) := by
  classical
  ext ⟨⟨l,a⟩,i⟩ ⟨⟨k,b⟩,j⟩
  by_cases h : l = k
  · subst k
    simp [linkAssemble, Matrix.blockDiagonal'_apply, Omega]
  · simp [linkAssemble, Matrix.blockDiagonal'_apply, Omega, h, Ne.symm h]

private theorem linkAssemble_valid {s : ℕ} {n m : Fin s → ℕ}
    (V : ∀ l, OscillatorCovariance (Fin (n l) ⊕ Fin (m l)))
    (hV : ∀ l, IsValidCov (V l)) : IsValidCov (linkAssemble V) := by
  classical
  refine ⟨by simp [linkAssemble, Matrix.transpose_submatrix, Matrix.blockDiagonal'_transpose,
      funext fun l => (hV l).1], ?_⟩
  have h := linkAssemble_psd _ (fun l => (hV l).2)
  convert h using 1
  rw [linkAssemble_omega]
  ext ⟨⟨l,a⟩,i⟩ ⟨⟨k,b⟩,j⟩
  by_cases h : l = k
  · subst k
    simp [linkAssemble, Matrix.blockDiagonal'_apply, repeater_cplx_apply]
  · simp [linkAssemble, Matrix.blockDiagonal'_apply, repeater_cplx_apply, h, Ne.symm h]

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo
private theorem covMinus {B : Type} [Fintype B] [DecidableEq B] {V : OscillatorCovariance B}
    (h : IsValidCov V) : (cplx V - Complex.I • cplx (Omega B)).PosSemidef := by
  have h' : (cplx V + Complex.I • cplx (Omega B)).PosSemidef := h.2
  have ht : (cplx V + Complex.I • cplx (Omega B)).transpose =
      cplx V - Complex.I • cplx (Omega B) := by
    ext i j
    have ha := congrFun (congrFun h.1 i) j
    have hb := congrFun (congrFun (repeater_omega_skew (B := B)) i) j
    change V j i = V i j at ha
    change Omega B j i = -Omega B i j at hb
    simp [ha, hb, repeater_cplx_apply, sub_eq_add_neg]
  exact ht ▸ h'.transpose

private theorem covariancePositive {B : Type} [Fintype B] [DecidableEq B]
    {V : OscillatorCovariance B} (h : IsValidCov V) : (cplx V).PosDef := by
  let F := Complex.I • cplx (Omega B)
  have hp : (cplx V + F).PosSemidef := h.2
  have hm : (cplx V - F).PosSemidef := covMinus h
  have hsum : (cplx V + F) + (cplx V - F) = (2 : ℝ) • cplx V := by
    rw [two_smul]
    abel
  have hh := hp.add hm
  rw [hsum] at hh
  have hv := hh.smul (show 0 ≤ (1/2 : ℝ) by norm_num)
  rw [smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul] at hv
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hv.1
  intro x hx
  apply lt_of_le_of_ne ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hv).2 x)
  intro hzero
  have he : (star x ⬝ᵥ (cplx V + F) *ᵥ x) + (star x ⬝ᵥ (cplx V - F) *ᵥ x) = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hsum, Matrix.smul_mulVec, dotProduct_smul,
      ← hzero, smul_zero]
  have ha := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hp).2 x
  have hb := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hm).2 x
  have h0a : star x ⬝ᵥ (cplx V + F) *ᵥ x = 0 :=
    le_antisymm (he ▸ le_add_of_nonneg_right hb) ha
  have h0b : star x ⬝ᵥ (cplx V - F) *ᵥ x = 0 := by simpa [h0a] using he
  have hxp := (hp.dotProduct_mulVec_zero_iff x).mp h0a
  have hxm := (hm.dotProduct_mulVec_zero_iff x).mp h0b
  have hfx : F *ᵥ x = 0 := by
    have hh := congrArg₂ Sub.sub hxp hxm
    change (cplx V + F) *ᵥ x - (cplx V - F) *ᵥ x = 0 - 0 at hh
    rw [← Matrix.sub_mulVec, show cplx V + F - (cplx V - F) = F + F by abel,
      Matrix.add_mulVec, sub_zero, ← two_smul ℂ] at hh
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have hω : cplx (Omega B) *ᵥ x = 0 := by
    change (Complex.I • cplx (Omega B)) *ᵥ x = 0 at hfx
    rw [Matrix.smul_mulVec] at hfx
    exact (smul_eq_zero.mp hfx).resolve_left Complex.I_ne_zero
  have hsq : cplx (Omega B) * cplx (Omega B) = -1 := by
    rw [← repeater_cplx_mul, repeater_omega_sq, repeater_cplx_neg, repeater_cplx_one]
  have hh := congrArg (fun y => cplx (Omega B) *ᵥ y) hω
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hsq, Matrix.neg_mulVec, Matrix.one_mulVec,
    neg_eq_zero] at hh
  exact hx hh

private def sliceWithPivot {K S : Type} (f : K → S) (z : S) : K ⊕ Unit → S :=
  Sum.elim f (fun _ => z)

private def scalarBlock (d : ℝ) : Matrix Unit Unit ℂ := fun _ _ => (d : ℂ)

private def pivotCol {K S : Type} (V : Matrix S S ℝ) (f : K → S) (z : S) :
    Matrix K Unit ℂ := fun i _ => (V (f i) z : ℂ)

private noncomputable def conditioned {K S : Type} (V : Matrix S S ℝ) (f : K → S) (z : S) :
    Matrix K K ℝ := fun i j => V (f i) (f j) - V (f i) z * V z (f j) / V z z

private theorem scalarBlock_pos {a : ℝ} (h : 0 < a) : (scalarBlock a).PosDef := by
  have hh : 0 < (a : ℂ) := (RCLike.ofReal_pos (K := ℂ)).mpr h
  convert Matrix.PosDef.diagonal (fun _ : Unit => hh) using 1
  ext ⟨⟩ ⟨⟩
  simp [scalarBlock]

private theorem sliceBlocks {K S : Type} (V : Matrix S S ℝ) (hV : V.transpose = V)
    (f : K → S) (z : S) :
    (cplx V).submatrix (sliceWithPivot f z) (sliceWithPivot f z) =
      fromBlocks (cplx (V.submatrix f f)) (pivotCol V f z) (pivotCol V f z)ᴴ
        (scalarBlock (V z z)) := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · have h := congrFun (congrFun hV (f j)) z
    change V z (f j) = V (f j) z at h
    simp [Matrix.submatrix_apply, sliceWithPivot, pivotCol, Matrix.fromBlocks,
      Matrix.conjTranspose_apply, repeater_cplx_apply, h, Complex.star_def]
  · rfl

private theorem pivotCorrection {K S : Type} (V : Matrix S S ℝ) (hV : V.transpose = V)
    (f : K → S) (z : S) :
    cplx (V.submatrix f f) -
      pivotCol V f z * (scalarBlock (V z z))⁻¹ * (pivotCol V f z)ᴴ =
      cplx (conditioned V f z) := by
  ext i j
  have h := congrFun (congrFun hV (f j)) z
  change V z (f j) = V (f j) z at h
  simp [Matrix.mul_apply, Fintype.sum_unique, Matrix.submatrix_apply, pivotCol, scalarBlock,
    repeater_cplx_apply, conditioned, h, Ring.inverse_eq_inv, Matrix.conjTranspose_apply,
    Complex.star_def, div_eq_mul_inv]
  ring

private theorem conditionedTranspose {K S : Type}
    (V : Matrix S S ℝ) (hV : V.transpose = V) (f : K → S) (z : S) :
    (conditioned V f z).transpose = conditioned V f z := by
  ext i j
  have h (p q : S) : V p q = V q p := (congrFun (congrFun hV q) p)
  change V (f j) (f i) - V (f j) z * V z (f i) / V z z = _
  rw [h (f j) (f i), h (f j) z, h z (f i), mul_comm]
  rfl

private theorem fracValid {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (V : OscillatorCovariance (A ⊕ B)) (g : ℝ) (h : FracExt V g) : IsValidCov V := by
  obtain ⟨hg0, hg1, Δ, hΔ, hp⟩ := h
  apply repeater_posValid
  have h0 := repeater_dsum_pos (A := A) _ (covMinus hΔ)
  have hR := hp.add (h0.smul (sub_nonneg.mpr hg1))
  convert hR using 1
  rw [repeater_omega_dsum, repeater_cplx_dsum]
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;>
    simp [dsum, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] <;> ring

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

private theorem sumCutTerms {s : ℕ} {J : Type} (γ : Fin s → ℝ) (l : Fin s)
    (P Q R : Matrix J J ℂ) :
    (∏ j, γ j) • R +
      (∑ j : Fin s, cutWeight γ j • (if j.val < l.val then P else if l.val < j.val then R else Q)) =
      (1 - prefTrans γ l.val) • P + cutWeight γ l • Q + (prefTrans γ l.val * γ l) • R := by
  classical
  have hI : ∀ j : Fin s,
      cutWeight γ j • (if j.val < l.val then P else if l.val < j.val then R else Q) =
        (if j.val < l.val then cutWeight γ j else 0) • P +
        (if j = l then cutWeight γ j else 0) • Q +
        (if l.val < j.val then cutWeight γ j else 0) • R := by
    intro j
    rcases lt_trichotomy j.val l.val with h | h | h
    · have he : j ≠ l := fun e => by subst e; exact lt_irrefl _ h
      simp [h, he, not_lt_of_ge h.le]
    · have he : j = l := Fin.ext h
      subst j
      simp
    · have he : j ≠ l := fun e => by subst e; exact lt_irrefl _ h
      simp [h, he, not_lt_of_ge h.le]
  simp_rw [hI, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [cutWeight_before γ (Nat.le_of_lt l.isLt), Finset.sum_ite_eq', if_pos (Finset.mem_univ l)]
  rw [add_comm ((∏ j, γ j) • R), add_assoc, ← add_smul]
  rw [add_comm (∑ i : Fin s, if l.val < i.val then cutWeight γ i else 0), cutWeight_after γ l]

private theorem fracAtOne {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (V : OscillatorCovariance (A ⊕ B)) (hV : IsValidCov V) : FracExt V 1 := by
  refine ⟨zero_le_one, le_rfl, 1, repeater_vacuum B, ?_⟩
  have h := covMinus hV
  rw [repeater_omega_dsum, repeater_cplx_dsum] at h
  convert h using 1
  congr 1
  ext ⟨a,i⟩ ⟨b,j⟩
  rcases a <;> rcases b <;>
    simp [dsum]

private theorem initialCutBound {s : ℕ} {n m : Fin s → ℕ}
    (γ : Fin s → ℝ) (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1)
    (V : ∀ ℓ, OscillatorCovariance (Fin (n ℓ) ⊕ Fin (m ℓ))) (hV : ∀ ℓ, IsValidCov (V ℓ)) :
    ∃ D : Fin s → OscillatorCovariance (LinkMode s n m),
      (∀ i, IsValidCov (D i)) ∧ IsValidCov (linkQCM γ V) ∧
      (cplx (linkQCM γ V) - ((∏ j, γ j) • (Complex.I • cplx (Omega _)) +
        ∑ i, cutWeight γ i • cutMatrix linkOwner i (D i))).PosSemidef := by
  classical
  let U (l : Fin s) := attenB (γ l) (V l)
  have hExt (l : Fin s) : FracExt (U l) (γ l) := by
    simpa only [mul_one] using GaussRepeaterNoGo.lemma_3 (V l) (γ l) 1
      (hγ l).1 (hγ l).2 (fracAtOne _ (hV l))
  have hU (l : Fin s) : IsValidCov (U l) := fracValid _ _ (hExt l)
  choose δ hδ hBound using fun l => (hExt l).2.2
  let E (r l : Fin s) : OscillatorCovariance (Fin (n l) ⊕ Fin (m l)) :=
    if l ≤ r then dsum (1 : OscillatorCovariance (Fin (n l))) (δ l) else U l
  let D (r : Fin s) := linkAssemble (E r)
  have hE (r l : Fin s) : IsValidCov (E r l) := by
    dsimp [E]
    split
    · exact covarianceDsum _ _ (repeater_vacuum _) (hδ l)
    · exact hU l
  refine ⟨D, fun r => linkAssemble_valid (E r) (hE r), linkAssemble_valid U hU, ?_⟩
  let S (l : Fin s) : Matrix ((Fin (n l) ⊕ Fin (m l)) × Fin 2) ((Fin (n l) ⊕ Fin (m l)) × Fin 2) ℂ :=
    dsum (Complex.I • cplx (Omega (Fin (n l))))
      (((1 - γ l : ℝ) : ℂ) • cplx (δ l) + (Complex.I * (γ l : ℂ)) • cplx (Omega (Fin (m l))))
  let T (l : Fin s) := (1 - prefTrans γ l.val) • cplx (U l) + prefTrans γ l.val • S l
  have hLocal (l : Fin s) : (cplx (U l) - T l).PosSemidef := by
    have h := (hBound l).smul (prefTrans_nonneg hγ l.val)
    have he : cplx (U l) - T l = prefTrans γ l.val • (cplx (U l) - S l) := by
      simp only [T, sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    exact h
  have h := linkAssemble_psd _ hLocal
  have hGlobal : (cplx (linkQCM γ V) - ((∏ j, γ j) • (Complex.I • cplx (Omega _)) +
        ∑ r, cutWeight γ r • cutMatrix linkOwner r (D r))) =
      linkAssemble (fun l => cplx (U l) - T l) := by
    have hStep (r l : Fin s) (a b : (Fin (n l) ⊕ Fin (m l)) × Fin 2) :
        cutMatrix (@linkOwner s n m) r (D r) (⟨l,a.1⟩,a.2) (⟨l,b.1⟩,b.2) =
        (if r.val < l.val then cplx (U l) else if l.val < r.val then
          Complex.I • cplx (Omega (Fin (n l) ⊕ Fin (m l))) else
          dsum (Complex.I • cplx (Omega (Fin (n l)))) (cplx (δ l))) a b := by
      rcases a with ⟨a,i⟩
      rcases b with ⟨b,j⟩
      rcases lt_trichotomy r.val l.val with hh | hh | hh
      · have hrl : ¬ l ≤ r := by exact Nat.not_le_of_gt hh
        have h1 : ¬ l.val ≤ r.val := by omega
        have h2 : ¬ l.val+1 ≤ r.val := by omega
        rcases a <;> rcases b <;>
          simp [cutMatrix, linkOwner, D, E, hrl, hh, h1, h2, linkAssemble,
            Matrix.blockDiagonal'_apply, repeater_cplx_apply]
      · have he : r = l := Fin.ext hh
        subst r
        rcases a <;> rcases b <;>
          simp [cutMatrix, linkOwner, D, E, linkAssemble, Matrix.blockDiagonal'_apply,
            repeater_cplx_apply, Omega, dsum]
      · have h1 : l.val ≤ r.val := hh.le
        have h2 : l.val+1 ≤ r.val := by omega
        rcases a <;> rcases b <;>
          simp [cutMatrix, linkOwner, hh, not_lt_of_ge h1, h1, h2,
            Matrix.smul_apply, smul_eq_mul, repeater_cplx_apply, Omega]
    have hsum (l : Fin s) :
        (∏ j, γ j) • (Complex.I • cplx (Omega (Fin (n l) ⊕ Fin (m l)))) +
          ∑ r, cutWeight γ r •
            (if r.val < l.val then cplx (U l) else if l.val < r.val then
              Complex.I • cplx (Omega (Fin (n l) ⊕ Fin (m l))) else
              dsum (Complex.I • cplx (Omega (Fin (n l)))) (cplx (δ l))) = T l := by
      rw [sumCutTerms]
      dsimp only [T]
      rw [repeater_omega_dsum, repeater_cplx_dsum]
      ext ⟨a,i⟩ ⟨b,j⟩
      rcases a <;> rcases b <;>
        simp [cutWeight, prefTrans_step, S, dsum, Complex.real_smul, Complex.ofReal_sub,
          Complex.ofReal_one, Complex.ofReal_mul, smul_eq_mul] <;> ring
    ext ⟨⟨l,a⟩,i⟩ ⟨⟨k,b⟩,j⟩
    by_cases hl : l = k
    · subst k
      have hs := congrFun (congrFun (hsum l) (a,i)) (b,j)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply] at hs ⊢
      have hc (r : Fin s) := hStep r l (a,i) (b,j)
      simp [linkQCM, linkAssemble, Matrix.blockDiagonal'_apply, Matrix.sum_apply, U, repeater_cplx_apply,
        Omega] at hs ⊢
      simp_rw [hc]
      exact hs
    · have hZero (r : Fin s) : cutMatrix (@linkOwner s n m) r (D r) (⟨l,a⟩,i) (⟨k,b⟩,j) = 0 := by
        simp [cutMatrix, D, linkAssemble, Matrix.blockDiagonal'_apply, repeater_cplx_apply,
          Omega, hl, Ne.symm hl]
      simp [hZero, linkQCM, linkAssemble, Matrix.sum_apply, Matrix.blockDiagonal'_apply, repeater_cplx_apply,
        Omega, hl, Ne.symm hl]
  rw [hGlobal]
  exact h

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

private theorem channelCplxAdd {M N : Type} (A B : Matrix M N ℝ) : cplx (A + B) = cplx A + cplx B := by
  ext i j
  simp [repeater_cplx_apply]

private theorem channelPos {I O : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (X : Matrix (O × Fin 2) (I × Fin 2) ℝ)
    (Y : OscillatorCovariance O) (h : IsPhysicalChannel X Y)
    (D : OscillatorCovariance I) (hD : IsValidCov D) : IsValidCov (channelAll X Y D) := by
  refine ⟨by simp [channelAll, Matrix.transpose_mul, Matrix.mul_assoc, hD.1, h.1], ?_⟩
  change (cplx (channelAll X Y D) + Complex.I • cplx (Omega O)).PosSemidef
  have he : cplx (channelAll X Y D) + Complex.I • cplx (Omega O) =
      (cplx X) * (cplx D + Complex.I • cplx (Omega I)) * (cplx X)ᴴ +
      (cplx Y + Complex.I • cplx (Omega O) - Complex.I • cplx (X * Omega I * X.transpose)) := by
    simp only [channelAll, repeater_cplx_mul, repeater_cplx_transpose, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, channelCplxAdd]
    abel
  rw [he]
  exact (hD.2.mul_mul_conjTranspose_same (cplx X)).add h.2

private theorem channelMinus {I O : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (X : Matrix (O × Fin 2) (I × Fin 2) ℝ)
    (Y : OscillatorCovariance O) (h : IsPhysicalChannel X Y) :
    (cplx X * (Complex.I • cplx (Omega I)) * (cplx X)ᴴ + cplx Y -
      Complex.I • cplx (Omega O)).PosSemidef := by
  have hT : (X * Omega I * X.transpose).transpose = -(X * Omega I * X.transpose) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      repeater_omega_skew, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have eq : (cplx Y + Complex.I • cplx (Omega O) - Complex.I • cplx (X * Omega I * X.transpose)).transpose =
      cplx X * (Complex.I • cplx (Omega I)) * (cplx X)ᴴ + cplx Y - Complex.I • cplx (Omega O) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← repeater_cplx_transpose, ← repeater_cplx_mul,
      ← repeater_cplx_mul]
    ext i j
    have hY := congrFun (congrFun h.1 i) j
    have hW := congrFun (congrFun (repeater_omega_skew (B := O)) i) j
    have hX := congrFun (congrFun hT i) j
    change Y j i = Y i j at hY
    change Omega O j i = -Omega O i j at hW
    change (X * Omega I * X.transpose) j i = -(X * Omega I * X.transpose) i j at hX
    simp [hY, hW, hX, repeater_cplx_apply, sub_eq_add_neg]
    ring
  exact eq ▸ h.2.transpose

private noncomputable def cutProj {s : ℕ} {O : Type} [DecidableEq O]
    (own : O → Fin (s + 1)) (r : Fin s) (b : Bool) : Matrix (O × Fin 2) (O × Fin 2) ℂ :=
  Matrix.diagonal (fun a => if decide ((own a.1).val ≤ r.val) = b then 1 else 0)

private theorem cutProj_star {s : ℕ} {O : Type} [DecidableEq O]
    (own : O → Fin (s + 1)) (r : Fin s) (b : Bool) : (cutProj own r b)ᴴ = cutProj own r b := by
  ext a d
  by_cases h : a = d
  · subst d
    simp only [cutProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    split <;> simp
  · simp [cutProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, h, Ne.symm h]

private theorem cutProj_intertwine {s : ℕ} {O I : Type} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (ownI : I → Fin (s + 1)) (ownO : O → Fin (s + 1))
    (r : Fin s) (b : Bool) (X : Matrix (O × Fin 2) (I × Fin 2) ℂ)
    (h : ∀ a d, ownO a.1 ≠ ownI d.1 → X a d = 0) :
    X * cutProj ownI r b = cutProj ownO r b * X := by
  ext a d
  simp only [cutProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases he : ownO a.1 = ownI d.1
  · rw [he]
    split <;> simp
  · simp [h a d he]

private theorem cutProj_noise {s : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (own : O → Fin (s + 1)) (r : Fin s) (Y : Matrix (O × Fin 2) (O × Fin 2) ℂ)
    (h : ∀ a d, own a.1 ≠ own d.1 → Y a d = 0) :
    Y = cutProj own r true * Y * cutProj own r true + cutProj own r false * Y * cutProj own r false := by
  ext a d
  simp only [cutProj, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases he : own a.1 = own d.1
  · rw [he]
    by_cases ha : (own d.1).val ≤ r.val <;> simp [ha]
  · simp [h a d he]

private theorem cutMatrix_proj {s : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (own : O → Fin (s + 1)) (r : Fin s) (D : OscillatorCovariance O) :
    cutMatrix own r D = cutProj own r true * (Complex.I • cplx (Omega O)) * cutProj own r true +
      cutProj own r false * cplx D * cutProj own r false := by
  ext a d
  simp only [cutProj, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    cutMatrix, Matrix.smul_apply, smul_eq_mul]
  by_cases ha : (own a.1).val ≤ r.val <;> by_cases hd : (own d.1).val ≤ r.val <;> simp [ha, hd]

private theorem channelOnCut {s : ℕ} {I O : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (ownI : I → Fin (s + 1)) (ownO : O → Fin (s + 1))
    (r : Fin s) (X : Matrix (O × Fin 2) (I × Fin 2) ℝ) (Y : OscillatorCovariance O)
    (h : IsPhysicalChannel X Y)
    (hx : ∀ a d, ownO a.1 ≠ ownI d.1 → X a d = 0)
    (hy : ∀ a d, ownO a.1 ≠ ownO d.1 → Y a d = 0)
    (D : OscillatorCovariance I) :
    (cplx X * cutMatrix ownI r D * (cplx X)ᴴ + cplx Y -
      cutMatrix ownO r (channelAll X Y D)).PosSemidef := by
  have hx' (b : Bool) := cutProj_intertwine ownI ownO r b (cplx X)
    (fun a d hne => by simp [repeater_cplx_apply, hx a d hne])
  have hxt (b : Bool) : cutProj ownI r b * (cplx X)ᴴ = (cplx X)ᴴ * cutProj ownO r b := by
    have hh := congrArg Matrix.conjTranspose (hx' b)
    simpa only [Matrix.conjTranspose_mul, cutProj_star] using hh
  have hy' := cutProj_noise ownO r (cplx Y)
    (fun a d hne => by simp [repeater_cplx_apply, hy a d hne])
  have ht := (channelMinus X Y h).mul_mul_conjTranspose_same (cutProj ownO r true)
  rw [cutProj_star] at ht
  have hd : cplx (channelAll X Y D) = cplx X * cplx D * (cplx X)ᴴ + cplx Y := by
    simp only [channelAll, channelCplxAdd, repeater_cplx_mul, repeater_cplx_transpose]
  convert ht using 1
  rw [cutMatrix_proj, cutMatrix_proj, hd]
  conv_lhs =>
    arg 1
    arg 2
    rw [hy']
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  repeat rw [← Matrix.mul_assoc]
  simp only [hx']
  simp only [Matrix.mul_assoc, hxt]
  abel

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

private def CutBound {s : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (own : O → Fin (s + 1)) (W : OscillatorCovariance O) (η : ℝ) (p : Fin s → ℝ) : Prop :=
  ∃ D : Fin s → OscillatorCovariance O, (∀ i, IsValidCov (D i)) ∧ IsValidCov W ∧
    (cplx W - (η • (Complex.I • cplx (Omega O)) + ∑ i, p i • cutMatrix own i (D i))).PosSemidef

private theorem weightedPsd {s : ℕ} {I : Type} [Fintype I] (η : ℝ) (p : Fin s → ℝ)
    (hη : 0 ≤ η) (hp : ∀ i, 0 ≤ p i)
    {F : Matrix I I ℂ} {G : Fin s → Matrix I I ℂ}
    (hF : F.PosSemidef) (hG : ∀ i, (G i).PosSemidef) :
    (η • F + ∑ i, p i • G i).PosSemidef :=
  (hF.smul hη).add (finitePsdSum (fun i => p i • G i) Finset.univ (fun i _ => (hG i).smul (hp i)))

private theorem cutBoundChannel {s : ℕ} {I O : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (ownI : I → Fin (s + 1)) (ownO : O → Fin (s + 1))
    (W : OscillatorCovariance I) (X : Matrix (O × Fin 2) (I × Fin 2) ℝ) (Y : OscillatorCovariance O)
    (hXY : IsPhysicalChannel X Y)
    (hx : ∀ a d, ownO a.1 ≠ ownI d.1 → X a d = 0)
    (hy : ∀ a d, ownO a.1 ≠ ownO d.1 → Y a d = 0)
    (η : ℝ) (p : Fin s → ℝ) (hη : 0 ≤ η) (hp : ∀ i, 0 ≤ p i) (ht : η + ∑ i, p i = 1)
    (hW : CutBound ownI W η p) : CutBound ownO (channelAll X Y W) η p := by
  obtain ⟨D,hD,hV,hbound⟩ := hW
  refine ⟨fun i => channelAll X Y (D i), fun i => channelPos X Y hXY _ (hD i),
    channelPos X Y hXY _ hV, ?_⟩
  let affine : Matrix (I × Fin 2) (I × Fin 2) ℂ → Matrix (O × Fin 2) (O × Fin 2) ℂ :=
    fun M => cplx X * M * (cplx X)ᴴ + cplx Y
  let PI : Matrix (I × Fin 2) (I × Fin 2) ℂ := Complex.I • cplx (Omega I)
  let PO : Matrix (O × Fin 2) (O × Fin 2) ℂ := Complex.I • cplx (Omega O)
  let CI (r : Fin s) := cutMatrix ownI r (D r)
  let CO (r : Fin s) := cutMatrix ownO r (channelAll X Y (D r))
  have hsum : (η • (affine PI - PO) + ∑ r, p r • (affine (CI r) - CO r)).PosSemidef :=
    weightedPsd η p hη hp (channelMinus X Y hXY) (fun r => channelOnCut ownI ownO r X Y hXY hx hy (D r))
  have h := (hbound.mul_mul_conjTranspose_same (cplx X)).add hsum
  change (cplx (channelAll X Y W) - (η • PO + ∑ r, p r • CO r)).PosSemidef
  have he : η • cplx Y + ∑ r, p r • cplx Y = cplx Y := by
    rw [← Finset.sum_smul, ← add_smul, ht, one_smul]
  convert h using 1
  simp only [channelAll, channelCplxAdd, repeater_cplx_mul, repeater_cplx_transpose, affine, PI, CI,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Matrix.mul_sum, Matrix.sum_mul]
  conv_lhs => rw [← he]
  abel

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

private def retainMode {O : Type} (o : O) (a : {m : O // m ≠ o} × Fin 2) : O × Fin 2 :=
  (a.1.val,a.2)

private theorem slicedOmega {O : Type} [DecidableEq O] (o : O) :
    (Complex.I • cplx (Omega O)).submatrix (sliceWithPivot (retainMode o) (o,0))
      (sliceWithPivot (retainMode o) (o,0)) =
    fromBlocks (Complex.I • cplx (Omega {m : O // m ≠ o})) 0 0 (0 : Matrix Unit Unit ℂ) := by
  ext (a | a) (b | b)
  · rcases a with ⟨a,i⟩
    rcases b with ⟨b,j⟩
    simp [sliceWithPivot, retainMode, Matrix.fromBlocks, Omega, repeater_cplx_apply, Subtype.coe_inj]
  · rcases a with ⟨a,i⟩
    simp [sliceWithPivot, retainMode, Matrix.fromBlocks, Omega, repeater_cplx_apply, a.property]
  · rcases b with ⟨b,j⟩
    simp [sliceWithPivot, retainMode, Matrix.fromBlocks, Omega, repeater_cplx_apply, Ne.symm b.property]
  · simp [sliceWithPivot, Matrix.fromBlocks, Omega, repeater_cplx_apply]

private theorem homPivot {O : Type} [Fintype O] [DecidableEq O]
    (V : OscillatorCovariance O) (hV : IsValidCov V) (o : O) :
    (scalarBlock (V (o, 0) (o, 0))).PosDef := by
  apply scalarBlock_pos
  exact (RCLike.ofReal_pos (K := ℂ)).mp ((covariancePositive hV).diag_pos (i := (o,0)))

private theorem sliceMinusHomodyne {O : Type} [Fintype O] [DecidableEq O]
    (V : OscillatorCovariance O) (hV : IsValidCov V) (o : O) :
    ((cplx V).submatrix (sliceWithPivot (retainMode o) (o,0)) (sliceWithPivot (retainMode o) (o,0)) -
      fromBlocks (cplx (homodyneAll o V)) 0 0 (0 : Matrix Unit Unit ℂ)).PosSemidef := by
  let f := retainMode o
  letI := (homPivot V hV o).isUnit.invertible
  rw [sliceBlocks V hV.1 f (o,0)]
  have he : fromBlocks (cplx (V.submatrix f f)) (pivotCol V f (o,0)) (pivotCol V f (o,0))ᴴ
        (scalarBlock (V (o,0) (o,0))) - fromBlocks (cplx (homodyneAll o V)) 0 0 (0 : Matrix Unit Unit ℂ) =
      fromBlocks (cplx (V.submatrix f f) - cplx (homodyneAll o V)) (pivotCol V f (o,0))
        (pivotCol V f (o,0))ᴴ (scalarBlock (V (o,0) (o,0))) := by
    ext (a | a) (b | b) <;> simp [Matrix.fromBlocks]
  rw [he]
  apply (Matrix.PosDef.fromBlocks₂₂ _ _ (homPivot V hV o)).mpr
  have hh := pivotCorrection V hV.1 f (o,0)
  change _ = cplx (homodyneAll o V) at hh
  rw [← hh]
  let A := cplx (V.submatrix f f)
  let B := pivotCol V f (o,0) * (scalarBlock (V (o,0) (o,0)))⁻¹ * (pivotCol V f (o,0))ᴴ
  change (A - (A - B) - B).PosSemidef
  rw [show A - (A - B) - B = 0 by abel]
  exact Matrix.PosSemidef.zero

private theorem homodyneValid {O : Type} [Fintype O] [DecidableEq O]
    (V : OscillatorCovariance O) (hV : IsValidCov V) (o : O) : IsValidCov (homodyneAll o V) := by
  refine ⟨conditionedTranspose V hV.1 (retainMode o) (o,0), ?_⟩
  let F := sliceWithPivot (retainMode o) (o,0)
  have h := hV.2.submatrix F
  have he : (cplx V + Complex.I • cplx (Omega O)).submatrix F F =
    fromBlocks (cplx (V.submatrix (retainMode o) (retainMode o)) + Complex.I • cplx (Omega _))
      (pivotCol V (retainMode o) (o,0)) (pivotCol V (retainMode o) (o,0))ᴴ
      (scalarBlock (V (o,0) (o,0))) := by
    change (cplx V).submatrix F F + (Complex.I • cplx (Omega O)).submatrix F F = _
    rw [sliceBlocks V hV.1 (retainMode o) (o,0), slicedOmega o, Matrix.fromBlocks_add,
      add_zero, add_zero, add_zero]
  change ((cplx V + Complex.I • cplx (Omega O)).submatrix F F).PosSemidef at h
  rw [he] at h
  letI := (homPivot V hV o).isUnit.invertible
  have h' := (Matrix.PosDef.fromBlocks₂₂ _ _ (homPivot V hV o)).mp h
  have hh := pivotCorrection V hV.1 (retainMode o) (o,0)
  change _ = cplx (homodyneAll o V) at hh
  change (cplx (homodyneAll o V) + Complex.I • cplx (Omega _)).PosSemidef
  rw [← hh]
  rw [sub_add_eq_add_sub]
  exact h'

private theorem sliceCutHomodyne {s : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (V : OscillatorCovariance O) (hV : IsValidCov V) (own : O → Fin (s + 1)) (r : Fin s) (o : O) :
    ∃ D : OscillatorCovariance {m : O // m ≠ o}, IsValidCov D ∧
    ((cutMatrix own r V).submatrix (sliceWithPivot (retainMode o) (o,0)) (sliceWithPivot (retainMode o) (o,0)) -
      fromBlocks (cutMatrix (fun m => own m.val) r D) 0 0 (0 : Matrix Unit Unit ℂ)).PosSemidef := by
  let f := retainMode o
  let F := sliceWithPivot f (o,0)
  by_cases ho : (own o).val ≤ r.val
  · refine ⟨V.submatrix f f, covarianceSubset Subtype.val Subtype.val_injective V hV, ?_⟩
    suffices he : (cutMatrix own r V).submatrix F F =
        fromBlocks (cutMatrix (fun m => own m.val) r (V.submatrix f f)) 0 0 (0 : Matrix Unit Unit ℂ) by
      rw [he, sub_self]
      exact Matrix.PosSemidef.zero
    ext (a | a) (b | b)
    · rcases a with ⟨a,i⟩
      rcases b with ⟨b,j⟩
      simp [F, f, cutMatrix, sliceWithPivot, retainMode, Matrix.fromBlocks, Omega, repeater_cplx_apply,
        Subtype.coe_inj] <;> rfl
    · rcases a with ⟨a,i⟩
      simp [F, f, cutMatrix, sliceWithPivot, retainMode, Matrix.fromBlocks, Omega, repeater_cplx_apply,
        a.property, ho]
    · rcases b with ⟨b,j⟩
      simp [F, f, cutMatrix, sliceWithPivot, retainMode, Matrix.fromBlocks, Omega, repeater_cplx_apply,
        Ne.symm b.property, ho]
    · simp [F, f, cutMatrix, sliceWithPivot, retainMode, Matrix.fromBlocks, Omega, repeater_cplx_apply, ho]
  · refine ⟨homodyneAll o V, homodyneValid V hV o, ?_⟩
    let P : Matrix (({m : O // m ≠ o} × Fin 2) ⊕ Unit) _ ℂ :=
      Matrix.diagonal (fun i => match i with
        | Sum.inl a => if (own a.1.val).val ≤ r.val then 0 else 1
        | Sum.inr _ => 1)
    have hP : Pᴴ = P := by
      ext a b
      by_cases he : a = b
      · subst b
        rcases a with a | a <;> simp [P, Matrix.conjTranspose_apply] <;> split <;> simp
      · simp [P, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, he, Ne.symm he]
    have h := (sliceMinusHomodyne V hV o).mul_mul_conjTranspose_same P
    rw [hP] at h
    convert h using 1
    ext (a | a) (b | b)
    · rcases a with ⟨a,i⟩
      rcases b with ⟨b,j⟩
      by_cases ha : (own a.val).val ≤ r.val <;> by_cases hb : (own b.val).val ≤ r.val <;>
        simp [P, F, f, cutMatrix, sliceWithPivot, retainMode, Matrix.fromBlocks, Omega, repeater_cplx_apply,
          Subtype.coe_inj, Matrix.diagonal_mul, Matrix.mul_diagonal, ha, hb]
    · rcases a with ⟨a,i⟩
      by_cases ha : (own a.val).val ≤ r.val <;>
        simp [P, F, f, cutMatrix, sliceWithPivot, retainMode, Matrix.fromBlocks, Matrix.diagonal_mul,
          Matrix.mul_diagonal, ha, ho]
    · rcases b with ⟨b,j⟩
      by_cases hb : (own b.val).val ≤ r.val <;>
        simp [P, F, f, cutMatrix, sliceWithPivot, retainMode, Matrix.fromBlocks, Matrix.diagonal_mul,
          Matrix.mul_diagonal, hb, ho]
    · simp [P, F, f, cutMatrix, sliceWithPivot, retainMode, Matrix.fromBlocks, Matrix.diagonal_mul,
        Matrix.mul_diagonal, ho]

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

private theorem cutBoundHomodyne {s : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (own : O → Fin (s + 1)) (W : OscillatorCovariance O) (o : O)
    (η : ℝ) (p : Fin s → ℝ) (hη : 0 ≤ η) (hp : ∀ i, 0 ≤ p i)
    (hW : CutBound own W η p) : CutBound (fun m : {m : O // m ≠ o} => own m.val) (homodyneAll o W) η p := by
  classical
  obtain ⟨D,hD,hV,hB⟩ := hW
  let T := {m : O // m ≠ o}
  let F := sliceWithPivot (retainMode o) (o,0)
  let P : Matrix (O × Fin 2) (O × Fin 2) ℂ := Complex.I • cplx (Omega O)
  let P' : Matrix (T × Fin 2) (T × Fin 2) ℂ := Complex.I • cplx (Omega T)
  let lift (M : Matrix (T × Fin 2) (T × Fin 2) ℂ) := fromBlocks M 0 0 (0 : Matrix Unit Unit ℂ)
  choose E hE hC using fun r => sliceCutHomodyne (D r) (hD r) own r o
  refine ⟨E,hE,homodyneValid W hV o,?_⟩
  let C (i : Fin s) := cutMatrix own i (D i)
  let C' (i : Fin s) := cutMatrix (fun m : T => own m.val) i (E i)
  let B := η • P' + ∑ i, p i • C' i
  have he : η • lift P' + ∑ i, p i • lift (C' i) = lift B := by
    ext (a | a) (b | b) <;>
      simp [lift, B, Matrix.fromBlocks, Matrix.sum_apply, Matrix.smul_apply]
  have hs := hB.submatrix F
  have hsum := finitePsdSum (fun i : Fin s => p i • ((C i).submatrix F F - lift (C' i))) Finset.univ
    (fun i _ => (hC i).smul (hp i))
  have htotal : ((cplx W).submatrix F F - lift B).PosSemidef := by
    convert hs.add hsum using 1
    rw [← he]
    change _ = (cplx W).submatrix F F - (η • P + ∑ i, p i • C i).submatrix F F + _
    have hlin : (η • P + ∑ i, p i • C i).submatrix F F =
        η • P.submatrix F F + ∑ i, p i • (C i).submatrix F F := by
      ext a b
      simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply]
    rw [hlin]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [show P.submatrix F F = lift P' from slicedOmega o]
    abel
  have hTop : ((cplx W).submatrix F F - lift B) =
      fromBlocks (cplx (W.submatrix (retainMode o) (retainMode o)) - B)
        (pivotCol W (retainMode o) (o,0)) (pivotCol W (retainMode o) (o,0))ᴴ
        (scalarBlock (W (o,0) (o,0))) := by
    rw [show (cplx W).submatrix F F = _ from sliceBlocks W hV.1 (retainMode o) (o,0)]
    ext (a | a) (b | b) <;> simp [lift, Matrix.fromBlocks]
  rw [hTop] at htotal
  letI := (homPivot W hV o).isUnit.invertible
  have hs' := (Matrix.PosDef.fromBlocks₂₂ _ _ (homPivot W hV o)).mp htotal
  have hh := pivotCorrection W hV.1 (retainMode o) (o,0)
  change _ = cplx (homodyneAll o W) at hh
  change (cplx (homodyneAll o W) - B).PosSemidef
  rw [← hh]
  rw [sub_right_comm]
  exact hs'

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo
open GaussEITomo (zflip)
private theorem blockMul {K : Type} [Semiring K] {A B C D E F : Type}
    [Fintype B] [Fintype E]
    (P : Matrix (A × Fin 2) (B × Fin 2) K) (Q : Matrix (B × Fin 2) (C × Fin 2) K)
    (R : Matrix (D × Fin 2) (E × Fin 2) K) (S : Matrix (E × Fin 2) (F × Fin 2) K) :
    dsum P R * dsum Q S = dsum (P * Q) (R * S) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, dsum]

private theorem blockStar {A B C D : Type}
    (P : Matrix (A × Fin 2) (B × Fin 2) ℂ) (R : Matrix (C × Fin 2) (D × Fin 2) ℂ) :
    (dsum P R)ᴴ = dsum Pᴴ Rᴴ := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [Matrix.conjTranspose_apply, dsum]

private theorem complexBlock {A B C D : Type}
    (P : Matrix (A × Fin 2) (B × Fin 2) ℝ) (R : Matrix (C × Fin 2) (D × Fin 2) ℝ) :
    cplx (dsum P R) = dsum (cplx P) (cplx R) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rcases i <;> rcases j <;> simp [dsum, repeater_cplx_apply]

private theorem complexAdd {r s : Type} (A B : Matrix r s ℝ) :
    cplx (A + B) = cplx A + cplx B := by
  ext i j
  simp [repeater_cplx_apply]

private def liftOption {I J : Type} (f : I → Option J) (N : Matrix J J ℂ) : Matrix I I ℂ :=
  fun i j => match f i, f j with | some a, some b => N a b | _, _ => 0

private theorem liftOption_pos {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (f : I → Option J) {N : Matrix J J ℂ} (hN : N.PosSemidef) :
    (liftOption f N).PosSemidef := by
  let S : Matrix I J ℂ := fun i j => if f i = some j then 1 else 0
  have h := hN.mul_mul_conjTranspose_same S
  have hSN (i : I) (j : J) : (S * N) i j =
      match f i with | none => 0 | some a => N a j := by
    rw [Matrix.mul_apply]
    cases e : f i <;> simp [S, e, ite_mul, Finset.sum_ite_eq]
  convert h using 1
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  cases hi : f i <;> cases hj : f j <;>
    simp [liftOption, hi, hj, hSN, S, Matrix.conjTranspose_apply, apply_ite, mul_ite, Finset.sum_ite_eq]

private theorem cplx_invData {I : Type} [Fintype I] [DecidableEq I] (D : Matrix I I ℝ)
    (ht : D.transpose = D) (h : (cplx D).PosDef) :
    pinvSym D = D⁻¹ ∧ cplx D⁻¹ = (cplx D)⁻¹ ∧ (D⁻¹).transpose = D⁻¹ := by
  have hc := (Matrix.isUnit_iff_isUnit_det (cplx D)).mp h.isUnit
  have hdet : IsUnit D.det := by
    change IsUnit ((Complex.ofRealHom.mapMatrix D).det) at hc
    rw [← Complex.ofRealHom.map_det] at hc
    rw [isUnit_iff_ne_zero] at hc ⊢
    exact fun h₀ => hc (by simp [h₀])
  have hu := (Matrix.isUnit_iff_isUnit_det D).mpr hdet
  have hp : pinvSym D = D⁻¹ := by
    unfold pinvSym
    rw [cfc_ringInverse_id D hu (show IsSelfAdjoint D from ht)]
    letI := hu.invertible
    rw [Ring.inverse_invertible, Matrix.invOf_eq_nonsing_inv]
  refine ⟨hp, ?_, by rw [Matrix.transpose_nonsing_inv, ht]⟩
  symm
  apply Matrix.inv_eq_right_inv
  rw [← repeater_cplx_mul, Matrix.mul_nonsing_inv _ hdet, repeater_cplx_one]

private theorem zflipTranspose {B : Type} [DecidableEq B] : (zflip B).transpose = zflip B := by
  exact Matrix.diagonal_transpose _

private theorem zflipOmega {B : Type} [Fintype B] [DecidableEq B] :
    zflip B * Omega B * zflip B = -Omega B := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have hidx : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hidx i with rfl | rfl <;> rcases hidx j with rfl | rfl <;>
    simp [zflip, Omega, Matrix.diagonal_mul, Matrix.mul_diagonal] <;>
    split_ifs <;> simp_all

private theorem choiTildeCertificates {B C : Type}
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (Γ : OscillatorCovariance (B ⊕ C)) (hΓ : IsValidCov Γ) :
    (choiTilde Γ).transpose = choiTilde Γ ∧
    (cplx (choiTilde Γ)).PosSemidef ∧
    (cplx (choiTilde Γ) - dsum (-(Complex.I • cplx (Omega B)))
      (Complex.I • cplx (Omega C))).PosSemidef := by
  let L := dsum (zflip B) (1 : OscillatorCovariance C)
  have hL : L.transpose = L := by rw [repeater_dsum_transpose, zflipTranspose, transpose_one]
  have hLt : (cplx L)ᴴ = cplx L := by rw [← repeater_cplx_transpose, hL]
  refine ⟨?_, ?_, ?_⟩
  · change (L * Γ * L).transpose = L * Γ * L
    simp [Matrix.transpose_mul, Matrix.mul_assoc, hΓ.1, hL]
  · change (cplx (L * Γ * L)).PosSemidef
    rw [repeater_cplx_mul, repeater_cplx_mul]
    have h := (covariancePositive hΓ).posSemidef.mul_mul_conjTranspose_same (cplx L)
    rwa [hLt] at h
  · have h := (covMinus hΓ).mul_mul_conjTranspose_same (cplx L)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hLt] at h
    rw [← repeater_cplx_mul, ← repeater_cplx_mul, ← repeater_cplx_mul, ← repeater_cplx_mul] at h
    change (cplx (L * Γ * L) - Complex.I • cplx (L * Omega (B ⊕ C) * L)).PosSemidef at h
    rw [repeater_omega_dsum, blockMul, blockMul, zflipOmega, one_mul, mul_one, complexBlock,
      repeater_cplx_neg] at h
    convert h using 1
    ext ⟨i,a⟩ ⟨j,b⟩
    rcases i <;> rcases j <;> simp [choiTilde, L, dsum]

end GaussRepeaterNoGo


namespace GaussRepeaterNoGo

open GaussEITomo (zflip)

private def choiSwap {I O : Type} : ((O × Fin 2) ⊕ (I × Fin 2)) → (I ⊕ O) × Fin 2 :=
  Sum.elim (fun a => (Sum.inr a.1,a.2)) (fun a => (Sum.inl a.1,a.2))

private noncomputable def choiMatrix {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (Γ : OscillatorCovariance (I ⊕ O)) : Matrix ((O × Fin 2) ⊕ (I × Fin 2)) ((O × Fin 2) ⊕ (I × Fin 2)) ℂ :=
  (cplx (choiTilde Γ)).submatrix choiSwap choiSwap

private def padIn {I O : Type} (D : Matrix (I × Fin 2) (I × Fin 2) ℂ) :
    Matrix ((O × Fin 2) ⊕ (I × Fin 2)) ((O × Fin 2) ⊕ (I × Fin 2)) ℂ := fromBlocks 0 0 0 D

private def padOut {I O : Type} (D : Matrix (O × Fin 2) (O × Fin 2) ℂ) :
    Matrix ((O × Fin 2) ⊕ (I × Fin 2)) ((O × Fin 2) ⊕ (I × Fin 2)) ℂ := fromBlocks D 0 0 0

private theorem padIn_psd {I O : Type} [Fintype I] [Fintype O] [DecidableEq I]
    {D : Matrix (I × Fin 2) (I × Fin 2) ℂ} (h : D.PosSemidef) : (padIn (O := O) D).PosSemidef := by
  let proj : (O × Fin 2) ⊕ (I × Fin 2) → Option (I × Fin 2) := Sum.elim (fun _ => none) some
  convert liftOption_pos proj h using 1
  ext (a | a) (b | b) <;> rfl

private theorem choiMatrix_quantum {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (Γ : OscillatorCovariance (I ⊕ O)) (hΓ : IsValidCov Γ) :
    (choiMatrix Γ + padIn (Complex.I • cplx (Omega I)) - padOut (Complex.I • cplx (Omega O))).PosSemidef := by
  have h := (choiTildeCertificates Γ hΓ).2.2.submatrix (choiSwap (I := I) (O := O))
  convert h using 1
  ext (a | a) (b | b) <;> rcases a with ⟨a,i⟩ <;> rcases b with ⟨b,j⟩ <;>
    simp [choiMatrix, choiSwap, padIn, padOut, dsum, Matrix.fromBlocks, Matrix.smul_apply, smul_eq_mul]

private theorem cplx_psd_real {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ} (h : M.PosSemidef) :
    (cplx M).PosSemidef := by
  have hG := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  obtain ⟨K,hK⟩ := hG
  have he : cplx M = (cplx K)ᴴ * cplx K := by
    rw [hK]
    change cplx (K.transpose * K) = _
    rw [repeater_cplx_mul, repeater_cplx_transpose]
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem choiMatrix_noise {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (Γ Γ₀ : OscillatorCovariance (I ⊕ O)) (h : (Γ - Γ₀).PosSemidef) :
    (choiMatrix Γ - choiMatrix Γ₀).PosSemidef := by
  let L := dsum (zflip I) (1 : OscillatorCovariance O)
  have hL : L.transpose = L := by rw [repeater_dsum_transpose, zflipTranspose, transpose_one]
  have hn := ((cplx_psd_real h).mul_mul_conjTranspose_same (cplx L)).submatrix (choiSwap (I := I) (O := O))
  rw [← repeater_cplx_transpose, hL, ← repeater_cplx_mul, ← repeater_cplx_mul,
    Matrix.mul_sub, Matrix.sub_mul, repeater_cplx_sub] at hn
  exact hn

private theorem covOfDominates {I : Type} [Fintype I] [DecidableEq I]
    (Γ Γ₀ : OscillatorCovariance I) (hΓ₀ : IsValidCov Γ₀) (h : (Γ - Γ₀).PosSemidef) : IsValidCov Γ := by
  have hs := h.isHermitian
  change (Γ - Γ₀).transpose = Γ - Γ₀ at hs
  refine ⟨?_,?_⟩
  · rw [Matrix.transpose_sub, hΓ₀.1, sub_left_inj] at hs
    exact hs
  · have he : cplx Γ + Complex.I • cplx (Omega I) =
        cplx (Γ - Γ₀) + (cplx Γ₀ + Complex.I • cplx (Omega I)) := by
      rw [repeater_cplx_sub]
      abel
    change (cplx Γ + Complex.I • cplx (Omega I)).PosSemidef
    rw [he]
    exact (cplx_psd_real h).add hΓ₀.2

private def choiOutIdx {I O : Type} (a : O × Fin 2) : (I ⊕ O) × Fin 2 := (Sum.inr a.1,a.2)
private def choiInIdx {I O : Type} (a : I × Fin 2) : (I ⊕ O) × Fin 2 := (Sum.inl a.1,a.2)

private theorem choiSchurData {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (Γ : OscillatorCovariance (I ⊕ O)) (hΓ : IsValidCov Γ)
    (V : OscillatorCovariance I) (hV : IsValidCov V) :
    ∃ (A : Matrix (O × Fin 2) (O × Fin 2) ℂ) (C : Matrix (O × Fin 2) (I × Fin 2) ℂ)
      (D : Matrix (I × Fin 2) (I × Fin 2) ℂ), D.PosDef ∧
      choiMatrix Γ + padIn (cplx V) = fromBlocks A C Cᴴ D ∧
      cplx (choiAll Γ V) = A - C * D⁻¹ * Cᴴ := by
  let G := choiTilde Γ
  let A := G.submatrix (choiOutIdx (I := I)) choiOutIdx
  let C := G.submatrix choiOutIdx choiInIdx
  let Gb := G.submatrix (choiInIdx (O := O)) choiInIdx
  let D := V + Gb
  obtain ⟨hGt,hG,_⟩ := choiTildeCertificates Γ hΓ
  have htGb : Gb.transpose = Gb := by dsimp [Gb]; rw [Matrix.transpose_submatrix, hGt]
  have htD : D.transpose = D := by simp [D, htGb, hV.1]
  have hp : (cplx D).PosDef := by
    rw [show D = V + Gb from rfl, channelCplxAdd]
    exact (covariancePositive hV).add_posSemidef (hG.submatrix choiInIdx)
  obtain ⟨hpD,hcD,_⟩ := cplx_invData D htD hp
  refine ⟨cplx A,cplx C,cplx D,hp,?_,?_⟩
  · ext (a | a) (b | b)
    · simp [choiMatrix, choiSwap, A, padIn, G, Matrix.fromBlocks, choiOutIdx] <;> rfl
    · simp [choiMatrix, choiSwap, C, padIn, G, Matrix.fromBlocks, choiOutIdx, choiInIdx] <;> rfl
    · have ht := congrFun (congrFun hGt (choiOutIdx (I := I) b)) (choiInIdx a)
      change G (choiInIdx a) (choiOutIdx b) = G (choiOutIdx b) (choiInIdx a) at ht
      simp [choiMatrix, choiSwap, C, padIn, G, Matrix.fromBlocks, choiOutIdx, choiInIdx,
        Matrix.conjTranspose_apply, repeater_cplx_apply] at ht ⊢
      exact_mod_cast ht
    · simp [choiMatrix, choiSwap, D, Gb, padIn, G, Matrix.fromBlocks, choiOutIdx, choiInIdx,
        repeater_cplx_apply, add_comm]
  · change cplx (A - C * pinvSym D * C.transpose) = _
    rw [hpD, repeater_cplx_sub, repeater_cplx_mul, repeater_cplx_mul, hcD, repeater_cplx_transpose]

private theorem choiExtract {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (Γ : OscillatorCovariance (I ⊕ O)) (hΓ : IsValidCov Γ)
    (V : OscillatorCovariance I) (hV : IsValidCov V) (P : Matrix (O × Fin 2) (O × Fin 2) ℂ) :
    (choiMatrix Γ + padIn (cplx V) - padOut P).PosSemidef ↔ (cplx (choiAll Γ V) - P).PosSemidef := by
  obtain ⟨A,C,D,hD,hB,hR⟩ := choiSchurData Γ hΓ V hV
  rw [hR, hB, show fromBlocks A C Cᴴ D - padOut (I := I) P = fromBlocks (A-P) C Cᴴ D by
    ext (a | a) (b | b) <;> simp [padOut, Matrix.fromBlocks]]
  letI := hD.isUnit.invertible
  rw [Matrix.PosDef.fromBlocks₂₂ _ _ hD]
  rw [show A - P - C * D⁻¹ * Cᴴ = A - C * D⁻¹ * Cᴴ - P by abel]

private theorem choiValid {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (Γ : OscillatorCovariance (I ⊕ O)) (hΓ : IsValidCov Γ)
    (V : OscillatorCovariance I) (hV : IsValidCov V) : IsValidCov (choiAll Γ V) := by
  apply repeater_posValid
  apply (choiExtract Γ hΓ V hV _).mp
  have h := (choiMatrix_quantum Γ hΓ).add (padIn_psd (O := O) (covMinus hV))
  convert h using 1
  ext (a | a) (b | b) <;> simp [padIn, padOut, Matrix.fromBlocks] <;> ring

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

open GaussEITomo (zflip)

private noncomputable def choiProj {s : ℕ} {I O : Type} [DecidableEq I] [DecidableEq O]
    (ownI : I → Fin (s+1)) (ownO : O → Fin (s+1)) (r : Fin s) (b : Bool) :
    Matrix ((O × Fin 2) ⊕ (I × Fin 2)) ((O × Fin 2) ⊕ (I × Fin 2)) ℂ :=
  Matrix.diagonal (fun a => if decide ((Sum.elim (ownO ∘ Prod.fst) (ownI ∘ Prod.fst) a).val ≤ r.val) = b then 1 else 0)

private theorem choiProj_star {s : ℕ} {I O : Type} [DecidableEq I] [DecidableEq O]
    (ownI : I → Fin (s+1)) (ownO : O → Fin (s+1)) (r : Fin s) (b : Bool) :
    (choiProj ownI ownO r b)ᴴ = choiProj ownI ownO r b := by
  ext a d
  by_cases h : a = d
  · subst d
    simp only [choiProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    split <;> simp
  · simp [choiProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, h, Ne.symm h]

private theorem choiLocal {s : ℕ} {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (ownI : I → Fin (s+1)) (ownO : O → Fin (s+1)) (r : Fin s) (Γ : OscillatorCovariance (I ⊕ O))
    (h : ∀ a b : (I ⊕ O) × Fin 2,
      Sum.elim ownI ownO a.1 ≠ Sum.elim ownI ownO b.1 → Γ a b = 0) :
    choiMatrix Γ = choiProj ownI ownO r true * choiMatrix Γ * choiProj ownI ownO r true +
      choiProj ownI ownO r false * choiMatrix Γ * choiProj ownI ownO r false := by
  let L := dsum (zflip I) (1 : OscillatorCovariance O)
  have hL : L = Matrix.diagonal (fun a => L a a) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    rcases a <;> rcases b <;> simp [L, dsum, zflip, Matrix.diagonal_apply, Matrix.one_apply]
  have hZ (a b : (I ⊕ O) × Fin 2)
      (hab : Sum.elim ownI ownO a.1 ≠ Sum.elim ownI ownO b.1) : (choiTilde Γ) a b = 0 := by
    change (L * Γ * L) a b = 0
    conv_lhs => rw [hL]
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, h a b hab]
  have hx (a : (O × Fin 2) ⊕ (I × Fin 2)) :
      Sum.elim ownI ownO (choiSwap a).1 = Sum.elim (ownO ∘ Prod.fst) (ownI ∘ Prod.fst) a := by
    cases a <;> rfl
  ext a b
  simp only [Matrix.add_apply, choiProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hab : Sum.elim (ownO ∘ Prod.fst) (ownI ∘ Prod.fst) a = Sum.elim (ownO ∘ Prod.fst) (ownI ∘ Prod.fst) b
  · rw [hab]
    by_cases ha : (Sum.elim (ownO ∘ Prod.fst) (ownI ∘ Prod.fst) b).val ≤ r.val <;> simp [ha]
  · have hne : Sum.elim ownI ownO (choiSwap a).1 ≠ Sum.elim ownI ownO (choiSwap b).1 := by
      rwa [hx a, hx b]
    have hz : choiMatrix Γ a b = 0 := by simp [choiMatrix, repeater_cplx_apply, hZ _ _ hne]
    simp [hz]

private theorem choiInCut {s : ℕ} {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (ownI : I → Fin (s+1)) (ownO : O → Fin (s+1)) (r : Fin s) (D : OscillatorCovariance I) :
    padIn (O := O) (cutMatrix ownI r D) =
      choiProj ownI ownO r true * padIn (Complex.I • cplx (Omega I)) * choiProj ownI ownO r true +
      choiProj ownI ownO r false * padIn (cplx D) * choiProj ownI ownO r false := by
  ext (a | a) (b | b)
  all_goals simp only [choiProj, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, padIn,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, mul_zero, add_zero, Sum.elim_inr, Function.comp_apply]
  simp only [cutMatrix, Matrix.smul_apply, smul_eq_mul]
  by_cases ha : (ownI a.1).val ≤ r.val <;> by_cases hb : (ownI b.1).val ≤ r.val <;> simp [ha,hb]

private theorem choiOutCut {s : ℕ} {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (ownI : I → Fin (s+1)) (ownO : O → Fin (s+1)) (r : Fin s) (D : OscillatorCovariance O) :
    padOut (I := I) (cutMatrix ownO r D) =
      choiProj ownI ownO r true * padOut (Complex.I • cplx (Omega O)) * choiProj ownI ownO r true +
      choiProj ownI ownO r false * padOut (cplx D) * choiProj ownI ownO r false := by
  ext (a | a) (b | b)
  all_goals simp only [choiProj, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, padOut,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, mul_zero, add_zero, Sum.elim_inl, Function.comp_apply]
  simp only [cutMatrix, Matrix.smul_apply, smul_eq_mul]
  by_cases ha : (ownO a.1).val ≤ r.val <;> by_cases hb : (ownO b.1).val ≤ r.val <;> simp [ha,hb]

private theorem choiOnCut {s : ℕ} {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (ownI : I → Fin (s+1)) (ownO : O → Fin (s+1)) (r : Fin s) (Γ : OscillatorCovariance (I ⊕ O))
    (hΓ : IsValidCov Γ) (h : ∀ a b : (I ⊕ O) × Fin 2,
      Sum.elim ownI ownO a.1 ≠ Sum.elim ownI ownO b.1 → Γ a b = 0)
    (V : OscillatorCovariance I) (hV : IsValidCov V) :
    (choiMatrix Γ + padIn (cutMatrix ownI r V) - padOut (cutMatrix ownO r (choiAll Γ V))).PosSemidef := by
  let P := choiProj ownI ownO r true
  let Q := choiProj ownI ownO r false
  have hC := (choiExtract Γ hΓ V hV (cplx (choiAll Γ V))).mpr (by
    rw [sub_self]
    exact Matrix.PosSemidef.zero)
  have hL := (choiMatrix_quantum Γ hΓ).mul_mul_conjTranspose_same P
  have hR := hC.mul_mul_conjTranspose_same Q
  convert hL.add hR using 1
  rw [show Pᴴ = P from choiProj_star _ _ _ _, show Qᴴ = Q from choiProj_star _ _ _ _,
    choiInCut ownI ownO r V, choiOutCut ownI ownO r (choiAll Γ V)]
  conv_lhs =>
    arg 1
    arg 1
    rw [choiLocal ownI ownO r Γ h]
  dsimp only [P,Q]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  abel

private theorem cutBoundChoi {s : ℕ} {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (ownI : I → Fin (s+1)) (ownO : O → Fin (s+1)) (Γ : OscillatorCovariance (I ⊕ O))
    (hΓ : IsSeparableChoi (Sum.elim ownI ownO) Γ) (V : OscillatorCovariance I)
    (η : ℝ) (p : Fin s → ℝ) (hη : 0 ≤ η) (hp : ∀ i, 0 ≤ p i) (ht : η + ∑ i, p i = 1)
    (hV : CutBound ownI V η p) : CutBound ownO (choiAll Γ V) η p := by
  obtain ⟨Γ₀, hΓ₀, hLoc, hNoise⟩ := hΓ
  obtain ⟨D,hD,hW,hB⟩ := hV
  have hFull := covOfDominates Γ Γ₀ hΓ₀ hNoise
  refine ⟨fun i => choiAll Γ₀ (D i), fun i => choiValid Γ₀ hΓ₀ _ (hD i), choiValid Γ hFull V hW, ?_⟩
  let B : Matrix (O × Fin 2) (O × Fin 2) ℂ :=
    η • (Complex.I • cplx (Omega O)) + ∑ r, p r • cutMatrix ownO r (choiAll Γ₀ (D r))
  change (cplx (choiAll Γ V) - B).PosSemidef
  apply (choiExtract Γ hFull V hW B).mp
  have h := ((choiMatrix_noise Γ Γ₀ hNoise).add (padIn_psd (O := O) hB)).add
    (weightedPsd η p hη hp (choiMatrix_quantum Γ₀ hΓ₀)
      (fun r => choiOnCut ownI ownO r Γ₀ hΓ₀ hLoc (D r) (hD r)))
  have htc : (η : ℂ) + ∑ r, (p r : ℂ) = 1 := by exact_mod_cast ht
  have hs : (∑ r, (p r : ℂ)) = 1 - (η : ℂ) := by linear_combination htc
  convert h using 1
  ext (a | a) (b | b) <;>
    simp [B, padIn, padOut, Matrix.fromBlocks, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, mul_add,
      ← Finset.sum_mul, hs] <;> ring

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

private theorem reachCutBound {s : ℕ} {I O : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (own₀ : I → Fin (s+1)) (V₀ : OscillatorCovariance I)
    (own : O → Fin (s+1)) (W : OscillatorCovariance O) (η : ℝ) (p : Fin s → ℝ)
    (hη : 0 ≤ η) (hp : ∀ r, 0 ≤ p r) (ht : η + ∑ r, p r = 1)
    (h₀ : CutBound own₀ V₀ η p) (hW : SepReach own₀ V₀ O own W) : CutBound own W η p := by
  induction hW with
  | refl => exact h₀
  | channel own₂ X Y _ hXY hx hy ih => exact cutBoundChannel _ own₂ _ X Y hXY hx hy η p hη hp ht ih
  | homodyne o _ ih => exact cutBoundHomodyne _ _ o η p hη hp ih
  | choi own₂ Γ _ hΓ ih => exact cutBoundChoi _ own₂ Γ hΓ _ η p hη hp ht ih

theorem _root_.solution (s : ℕ) (hs : 1 ≤ s) (n m : Fin s → ℕ)
    (V : ∀ ℓ, OscillatorCovariance (Fin (n ℓ) ⊕ Fin (m ℓ))) (hV : ∀ ℓ, IsValidCov (V ℓ))
    (γ : Fin s → ℝ) (hγ : ∀ ℓ, 0 ≤ γ ℓ ∧ γ ℓ ≤ 1)
    {O : Type} [Fintype O] [DecidableEq O] (own : O → Fin (s + 1)) (W : OscillatorCovariance O)
    (hW : SepReach (linkOwner (n := n) (m := m)) (linkQCM γ V) O own W) :
    FracExt (nodePairQCM own 0 (Fin.last s) W) (∏ ℓ, γ ℓ) := by
  let η := ∏ i, γ i
  let p := cutWeight γ
  have hη : 0 ≤ η := Finset.prod_nonneg (fun i _ => (hγ i).1)
  have hη₁ : η ≤ 1 := Finset.prod_le_one (fun i _ => (hγ i).1) (fun i _ => (hγ i).2)
  have hp : ∀ i, 0 ≤ p i := cutWeight_nonneg hγ
  have hsum : ∑ i, p i = 1 - η := cutWeight_all γ
  have ht : η + ∑ i, p i = 1 := by rw [hsum]; ring
  obtain ⟨D,hD,_,hb⟩ := reachCutBound _ _ own W η p hη hp ht (initialCutBound γ hγ V hV) hW
  exact fractionFromCuts hs own W η hη hη₁ p hp hsum D hD hb

end GaussRepeaterNoGo

