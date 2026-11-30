-- Prove2me | solution 1 for LindbladTolerant.Testing.Aux.lindblad_evolution_channel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:10:09.568257+00:00
-- url     : https://prove2.me/submissions/7574ab3e-6a55-4f26-8752-d597ab089991

import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model
import Theorems.hex_ba.hex_f1.Thm_LieTrotter_trotter_product

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix

namespace LindbladTolerant.Testing.TNCPch
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false

section gen
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

lemma isClosed_posSemidef {m : Type} [Fintype m] : IsClosed {A : Matrix m m ℂ | A.PosSemidef} := by
  have e : {A : Matrix m m ℂ | A.PosSemidef} =
      {A | Aᴴ = A} ∩ ⋂ v : m → ℂ, {A | 0 ≤ star v ⬝ᵥ A *ᵥ v} := by
    ext A; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, posSemidef_iff_dotProduct_mulVec]; rfl
  rw [e]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_id) (isClosed_iInter (fun v => ?_))
  exact isClosed_le continuous_const (by
    simp only [dotProduct, mulVec]
    fun_prop)

lemma continuous_tensorId (x : Op (I × K)) :
    Continuous (fun g : Super I I => tensorId g x) := by
  unfold tensorId; fun_prop

lemma tensorId_eq_mulVec (g : Super I I) (x : Op (I × K)) (i j : I × K) :
    tensorId g x i j = (g *ᵥ (fun p : I × I => x (p.1, i.2) (p.2, j.2))) (i.1, j.1) := by
  simp [tensorId, mulVec, dotProduct, Fintype.sum_prod_type]

lemma tensorId_mul (g h : Super I I) (x : Op (I × K)) : tensorId (g * h) x = tensorId g (tensorId h x) := by
  funext i j
  rw [tensorId_eq_mulVec, tensorId_eq_mulVec, ← Matrix.mulVec_mulVec]
  congr 2
  funext p
  rw [tensorId_eq_mulVec]

lemma tensorId_add (g h : Super I I) (x : Op (I × K)) : tensorId (g + h) x = tensorId g x + tensorId h x := by
  funext i j; simp [tensorId, add_mul, Finset.sum_add_distrib]

lemma tensorId_smul (c : ℂ) (g : Super I I) (x : Op (I × K)) : tensorId (c • g) x = c • tensorId g x := by
  funext i j; simp [tensorId, Finset.mul_sum, mul_assoc]

lemma tensorId_one (x : Op (I × K)) : tensorId (1 : Super I I) x = x := by
  funext i j
  simp only [tensorId, Matrix.one_apply, Prod.ext_iff]
  rw [Finset.sum_eq_single i.1 (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  rw [Finset.sum_eq_single j.1 (fun s _ hs => by simp [Ne.symm hs]) (by simp)]
  simp

lemma tensorId_zero (x : Op (I × K)) : tensorId (0 : Super I I) x = 0 := by
  funext i j; simp [tensorId]

lemma isCP_of_tendsto (f : ℕ → Super I I) (g : Super I I) (hf : Filter.Tendsto f Filter.atTop (nhds g))
    (h : ∀ m, IsCP (f m)) : IsCP g := by
  intro r x hx
  have ht := ((continuous_tensorId x).tendsto g).comp hf
  exact isClosed_posSemidef.mem_of_tendsto ht (Filter.Eventually.of_forall (fun m => h m r x hx))

lemma isCP_add {g h : Super I I} (hg : IsCP g) (hh : IsCP h) : IsCP (g + h) := by
  intro r x hx; rw [tensorId_add]; exact (hg r x hx).add (hh r x hx)

lemma isCP_zero : IsCP (0 : Super I I) := by
  intro r x hx; rw [tensorId_zero]; exact PosSemidef.zero

lemma isCP_smul {g : Super I I} (hg : IsCP g) (c : ℝ) (hc : 0 ≤ c) : IsCP ((c : ℂ) • g) := by
  intro r x hx; rw [tensorId_smul]
  have := (hg r x hx).smul (a := c) hc
  rwa [show ((c : ℂ) • tensorId g x) = c • tensorId g x by rw [Complex.coe_smul]]

lemma isCP_mul {g h : Super I I} (hg : IsCP g) (hh : IsCP h) : IsCP (g * h) := by
  intro r x hx; rw [tensorId_mul]; exact hg r _ (hh r x hx)

lemma isCP_one : IsCP (1 : Super I I) := by
  intro r x hx; rw [tensorId_one]; exact hx

lemma isCP_pow {g : Super I I} (hg : IsCP g) (m : ℕ) : IsCP (g ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isCP_one
  | succ m ih => rw [pow_succ]; exact isCP_mul ih hg

lemma isCP_sum {ι : Type} (s : Finset ι) (f : ι → Super I I) (h : ∀ i ∈ s, IsCP (f i)) :
    IsCP (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCP_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isCP_add (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma isCP_exp (g : Super I I) (hg : IsCP g) : IsCP (NormedSpace.exp g) := by
  let _ : NormedRing (Super I I) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Super I I) := Matrix.linftyOpNormedAlgebra
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) g).tendsto_sum_nat
  refine isCP_of_tendsto _ _ h (fun N => isCP_sum _ _ (fun m _ => ?_))
  have := isCP_smul (isCP_pow hg m) ((m.factorial : ℝ)⁻¹) (by positivity)
  convert this using 2
  push_cast; rfl

def ampL (a : Op I) : Matrix (I × K) (I × K) ℂ := fun u v => a u.1 v.1 * (if u.2 = v.2 then 1 else 0)

lemma amp_mul (a : Op I) (y : Matrix (I × K) (I × K) ℂ) (u v : I × K) :
    ((ampL a : Matrix (I × K) (I × K) ℂ) * y) u v = ∑ r, a u.1 r * y (r, u.2) v := by
  simp only [ampL, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp

lemma mul_amp (b : Op I) (y : Matrix (I × K) (I × K) ℂ) (u v : I × K) :
    (y * (ampL b : Matrix (I × K) (I × K) ℂ)) u v = ∑ s, y u (s, v.2) * b s v.1 := by
  simp only [ampL, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']; simp

lemma tensorId_leftRight (a b : Op I) (x : Op (I × K)) :
    tensorId (leftRight a b) x = (ampL a : Matrix (I × K) (I × K) ℂ) * x * ampL b := by
  funext i j
  rw [mul_amp]
  simp only [amp_mul, tensorId, leftRight, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
  ring

lemma amp_conjTranspose (a : Op I) : (ampL (K := K) a)ᴴ = ampL aᴴ := by
  funext u v; simp only [ampL, conjTranspose_apply, eq_comm]; split_ifs <;> simp

lemma isCP_conj (a : Op I) : IsCP (leftRight a aᴴ) := by
  intro r x hx
  rw [tensorId_leftRight, ← amp_conjTranspose]
  exact hx.mul_mul_conjTranspose_same _

end gen

section lr
variable {I : Type} [Fintype I] [DecidableEq I]

lemma leftRight_mul (a b c d : Op I) : leftRight a b * leftRight c d = leftRight (a * c) (d * b) := by
  funext ij rs
  simp only [leftRight, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  ring

lemma leftRight_add_left (a a' b : Op I) : leftRight (a + a') b = leftRight a b + leftRight a' b := by
  funext ij rs; simp [leftRight, add_mul]

lemma leftRight_add_right (a b b' : Op I) : leftRight a (b + b') = leftRight a b + leftRight a b' := by
  funext ij rs; simp [leftRight, mul_add]

lemma leftRight_smul_left (c : ℂ) (a b : Op I) : leftRight (c • a) b = c • leftRight a b := by
  funext ij rs; simp [leftRight, mul_assoc]

lemma leftRight_smul_right (c : ℂ) (a b : Op I) : leftRight a (c • b) = c • leftRight a b := by
  funext ij rs; simp [leftRight]; ring

lemma leftRight_one_one : leftRight (1 : Op I) 1 = 1 := by
  funext ij rs
  simp only [leftRight, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : ij.1 = rs.1 <;> by_cases h2 : rs.2 = ij.2 <;> simp [h1, h2] <;> exact fun h => h2 h.symm

lemma leftRight_left_pow (a : Op I) (m : ℕ) : leftRight a 1 ^ m = leftRight (a ^ m) 1 := by
  induction m with
  | zero => simp [leftRight_one_one]
  | succ m ih => rw [pow_succ, ih, leftRight_mul, pow_succ, one_mul]

lemma leftRight_right_pow (b : Op I) (m : ℕ) : leftRight 1 b ^ m = leftRight 1 (b ^ m) := by
  induction m with
  | zero => simp [leftRight_one_one]
  | succ m ih => rw [pow_succ, ih, leftRight_mul, mul_one, pow_succ']

lemma exp_map_of_pow {A B : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] (f : A →L[ℂ] B) (hpow : ∀ (x : A) (m : ℕ), f (x ^ m) = (f x) ^ m) (x : A) :
    f (NormedSpace.exp x) = NormedSpace.exp (f x) := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x).mapL f
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (f x)
  simp only [map_smul, hpow] at h1
  exact h1.unique h2

lemma exp_drift_aux (G : Op I) (s : ℝ) :
    NormedSpace.exp (leftRight ((s : ℂ) • G) 1) = leftRight (NormedSpace.exp ((s : ℂ) • G)) 1 ∧
    NormedSpace.exp (leftRight 1 ((s : ℂ) • Gᴴ)) = leftRight 1 (NormedSpace.exp ((s : ℂ) • Gᴴ)) := by
  let _ : NormedRing (Op I) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Op I) := Matrix.linftyOpNormedAlgebra
  let _ : NormedRing (Super I I) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Super I I) := Matrix.linftyOpNormedAlgebra
  let φ : Op I →L[ℂ] Super I I :=
    ⟨{ toFun := fun a => leftRight a 1
       map_add' := fun a b => leftRight_add_left a b 1
       map_smul' := fun c a => leftRight_smul_left c a 1 }, by
      show Continuous fun a : Op I => leftRight a 1
      unfold leftRight; fun_prop⟩
  let ψ : Op I →L[ℂ] Super I I :=
    ⟨{ toFun := fun b => leftRight 1 b
       map_add' := fun a b => leftRight_add_right 1 a b
       map_smul' := fun c a => leftRight_smul_right c 1 a }, by
      show Continuous fun b : Op I => leftRight 1 b
      unfold leftRight; fun_prop⟩
  have hφ : ∀ (x : Op I) (m : ℕ), φ (x ^ m) = (φ x) ^ m := fun x m => (leftRight_left_pow x m).symm
  have hψ : ∀ (x : Op I) (m : ℕ), ψ (x ^ m) = (ψ x) ^ m := fun x m => (leftRight_right_pow x m).symm
  have e1 := (exp_map_of_pow φ hφ ((s : ℂ) • G)).symm
  have e2 := (exp_map_of_pow ψ hψ ((s : ℂ) • Gᴴ)).symm
  exact ⟨e1, e2⟩

lemma exp_drift (G : Op I) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • (leftRight G 1 + leftRight 1 Gᴴ)) =
      leftRight (NormedSpace.exp ((s : ℂ) • G)) (NormedSpace.exp ((s : ℂ) • G))ᴴ := by
  have hc : Commute (leftRight G 1) (leftRight 1 Gᴴ) := by
    show leftRight G 1 * leftRight 1 Gᴴ = leftRight 1 Gᴴ * leftRight G 1
    rw [leftRight_mul, leftRight_mul, mul_one, one_mul, mul_one, one_mul]
  rw [smul_add, Matrix.exp_add_of_commute _ _ ((hc.smul_left (s : ℂ)).smul_right (s : ℂ)),
    ← leftRight_smul_left, ← leftRight_smul_right]
  obtain ⟨e1, e2⟩ := exp_drift_aux G s
  have e3 : NormedSpace.exp ((s : ℂ) • Gᴴ) = (NormedSpace.exp ((s : ℂ) • G))ᴴ := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul]
    congr 2
    simp
  rw [e1, e2, e3, leftRight_mul, mul_one, mul_one]

lemma isCP_exp_drift (G : Op I) (s : ℝ) :
    IsCP (NormedSpace.exp ((s : ℂ) • (leftRight G 1 + leftRight 1 Gᴴ))) := by
  rw [exp_drift]; exact isCP_conj _

lemma applySuper_leftRight (a b y : Op I) : applySuper (leftRight a b) y = a * y * b := by
  funext i j
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)); ring

lemma applySuper_mul' (g h : Super I I) (y : Op I) :
    applySuper (g * h) y = applySuper g (applySuper h y) := by
  funext i j
  have e : ∀ (g : Super I I) (y : Op I) (i j : I),
      applySuper g y i j = (g *ᵥ (fun p : I × I => y p.1 p.2)) (i, j) := by
    intro g y i j; simp [applySuper, mulVec, dotProduct, Fintype.sum_prod_type]
  rw [e, e, ← Matrix.mulVec_mulVec]
  congr 2; funext p; rw [e]

lemma applySuper_one' (y : Op I) : applySuper (1 : Super I I) y = y := by
  funext i j
  simp only [applySuper, Matrix.one_apply, Prod.ext_iff]
  rw [Finset.sum_eq_single i (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  rw [Finset.sum_eq_single j (fun s _ hs => by simp [Ne.symm hs]) (by simp)]
  simp

lemma applySuper_add' (g h : Super I I) (y : Op I) :
    applySuper (g + h) y = applySuper g y + applySuper h y := by
  funext i j; simp [applySuper, add_mul, Finset.sum_add_distrib]

lemma applySuper_sub' (g h : Super I I) (y : Op I) :
    applySuper (g - h) y = applySuper g y - applySuper h y := by
  funext i j; simp [applySuper, sub_mul, Finset.sum_sub_distrib]

lemma applySuper_smul' (c : ℂ) (g : Super I I) (y : Op I) :
    applySuper (c • g) y = c • applySuper g y := by
  funext i j; simp [applySuper, Finset.mul_sum, mul_assoc]

lemma applySuper_sum' {ι : Type} (s : Finset ι) (f : ι → Super I I) (y : Op I) :
    applySuper (∑ i ∈ s, f i) y = ∑ i ∈ s, applySuper (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => funext i j; simp [applySuper]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, applySuper_add', ih]

lemma conjugation_eq (l : Op I) : conjugation l = leftRight l lᴴ := by
  funext ij rs; simp [conjugation, leftRight, conjTranspose_apply]

end lr

variable {n : ℕ}

lemma generator_split (r : LindbladRepresentation n) :
    generator r = (∑ a, conjugation (r.jump a)) +
      (leftRight ((-Complex.I) • r.hamiltonian - (1/2 : ℂ) • representationA r) 1 +
       leftRight 1 ((-Complex.I) • r.hamiltonian - (1/2 : ℂ) • representationA r)ᴴ) := by
  have hA : (representationA r)ᴴ = representationA r := by
    unfold representationA
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hH : (r.hamiltonian)ᴴ = r.hamiltonian := r.hermitian
  have hG : ((-Complex.I) • r.hamiltonian - (1/2 : ℂ) • representationA r)ᴴ =
      Complex.I • r.hamiltonian - (1/2 : ℂ) • representationA r := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hA, hH]
    congr 1
    · congr 1; simp
    · congr 1; simp
  rw [hG]
  unfold generator hamiltonianGenerator representationD
  funext ij rs
  simp only [leftRight, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  ring

lemma generator_trace (r : LindbladRepresentation n) (y : Op (Qubits n)) :
    (applySuper (generator r) y).trace = 0 := by
  unfold generator hamiltonianGenerator representationD
  simp only [applySuper_add', applySuper_sub', applySuper_smul', applySuper_sum', applySuper_leftRight,
    conjugation_eq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum,
    Matrix.mul_one, Matrix.one_mul]
  unfold representationA
  rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  have h1 : ∀ a, ((r.jump a) * y * (r.jump a)ᴴ).trace = ((r.jump a)ᴴ * r.jump a * y).trace := by
    intro a; rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  have h2 : ∀ a, (y * ((r.jump a)ᴴ * r.jump a)).trace = ((r.jump a)ᴴ * r.jump a * y).trace := by
    intro a; rw [Matrix.trace_mul_comm]
  simp only [h1, h2, Matrix.trace_mul_comm y r.hamiltonian, smul_eq_mul]
  ring

end LindbladTolerant.Testing.TNCPch

open LindbladTolerant.Testing LindbladTolerant.Testing.TNCPch in
theorem solution {n : ℕ} (g : Super (Qubits n) (Qubits n))
    (hg : IsLindblad g) (t : ℝ) (ht : 0 ≤ t) :
    IsCP (evolution g t) ∧
      ∀ x : Op (Qubits n), (applySuper (evolution g t) x).trace = x.trace := by
  obtain ⟨r, rfl⟩ := hg
  constructor
  · set G := (-Complex.I) • r.hamiltonian - (1/2 : ℂ) • representationA r
    unfold evolution
    rw [generator_split, smul_add]
    have T : Filter.Tendsto (fun m : ℕ => (NormedSpace.exp (((m : ℝ)⁻¹ : ℂ) • ((t : ℂ) • ∑ a, conjugation (r.jump a))) *
        NormedSpace.exp (((m : ℝ)⁻¹ : ℂ) • ((t : ℂ) • (leftRight G 1 + leftRight 1 Gᴴ)))) ^ m)
        Filter.atTop (nhds (NormedSpace.exp ((t : ℂ) • ∑ a, conjugation (r.jump a) +
          (t : ℂ) • (leftRight G 1 + leftRight 1 Gᴴ)))) := by
      let _ : NormedRing (Super (Qubits n) (Qubits n)) := Matrix.linftyOpNormedRing
      let _ : NormedAlgebra ℝ (Super (Qubits n) (Qubits n)) := Matrix.linftyOpNormedAlgebra
      let _ : NormOneClass (Super (Qubits n) (Qubits n)) := Matrix.linfty_opNormOneClass
      have T := LieTrotter.trotter_product ((t : ℂ) • ∑ a, conjugation (r.jump a))
        ((t : ℂ) • (leftRight G 1 + leftRight 1 Gᴴ))
      have e : ∀ (s : ℝ) (X : Super (Qubits n) (Qubits n)), s • X = (s : ℂ) • X := by
        intro s X; ext i j; simp [Complex.real_smul]
      simp only [e] at T
      push_cast at T
      exact T
    refine isCP_of_tendsto _ _ T (fun m => isCP_pow (isCP_mul ?_ ?_) m)
    · rw [smul_smul, show ((m : ℝ)⁻¹ : ℂ) * (t : ℂ) = (((m : ℝ)⁻¹ * t : ℝ) : ℂ) by push_cast; ring]
      refine isCP_exp _ (isCP_smul ?_ _ (by positivity))
      exact isCP_sum _ _ (fun a _ => by rw [conjugation_eq]; exact isCP_conj _)
    · rw [smul_smul, show ((m : ℝ)⁻¹ : ℂ) * (t : ℂ) = (((m : ℝ)⁻¹ * t : ℝ) : ℂ) by push_cast; ring]
      exact isCP_exp_drift G _
  · intro x
    let _ : NormedRing (Super (Qubits n) (Qubits n)) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Super (Qubits n) (Qubits n)) := Matrix.linftyOpNormedAlgebra
    let τ : Super (Qubits n) (Qubits n) →L[ℂ] ℂ :=
      ⟨{ toFun := fun g => (applySuper g x).trace
         map_add' := fun g h => by rw [applySuper_add', Matrix.trace_add]
         map_smul' := fun c g => by rw [applySuper_smul', Matrix.trace_smul]; rfl }, by
        show Continuous fun g : Super (Qubits n) (Qubits n) => (applySuper g x).trace
        unfold applySuper Matrix.trace Matrix.diag; fun_prop⟩
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • generator r)).mapL τ
    have h2 : HasSum (fun m : ℕ => τ ((m.factorial : ℂ)⁻¹ • ((t : ℂ) • generator r) ^ m))
        (if (0 : ℕ) = 0 then x.trace else 0) := by
      rw [if_pos rfl]
      convert hasSum_ite_eq 0 x.trace using 1
      funext m
      show ((applySuper ((m.factorial : ℂ)⁻¹ • ((t : ℂ) • generator r) ^ m) x).trace) = _
      rw [smul_pow, applySuper_smul', applySuper_smul', Matrix.trace_smul, Matrix.trace_smul]
      by_cases hm : m = 0
      · subst hm; simp [applySuper_one']
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [if_neg hm, pow_succ' (generator r) k, applySuper_mul', generator_trace]; simp
    have := h1.unique h2
    rw [if_pos rfl] at this
    exact this
