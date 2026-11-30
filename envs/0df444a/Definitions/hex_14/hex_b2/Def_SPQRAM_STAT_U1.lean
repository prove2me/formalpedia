-- Prove2me | Definitions.hex_14.hex_b2.Def_SPQRAM_STAT_U1
-- name    : SPQRAM_STAT_U1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:18:34.052145+00:00
-- url     : https://prove2.me/theorems/14b2a8ad-5b1a-5704-b4c8-ce9dcc147129
-- title:
--   Static imprecision proof library, part 1
-- statement:
--   Supporting library for the static-imprecision bound of the scalable passive QRAM (Theorem `static_query_bound`): definitions of the branch-local Hamiltonians, compressions and retained states, with Hermiticity, unitarity and pure-state reduction lemmas. It contains auxiliary definitions together with the lemmas proved about them; it is used only as a dependency of the static query bound.
-- source:
--   Scalable Passive QRAM mission; static imprecision theorem (noise robustness under static Hamiltonian errors)

import Theorems.hex_6f.hex_9c.Thm_ScalablePassiveQRAM_Device_algorithm_hybrid
import Theorems.hex_11.hex_8a.Thm_ScalablePassiveQRAM_Device_trace_norm_toolkit
import Theorems.hex_e4.hex_91.Thm_ScalablePassiveQRAM_Device_matrix_exp_toolkit
import Mathlib

open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device.STAT
open ScalablePassiveQRAM.Device
local instance statHermDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance statHermDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

def Gx {n : ℕ} (E : StaticErrors n) (x : Address n) : Finset (Fin E.count) :=
  Finset.univ.filter fun α => Disjoint (E.support α) (extendedFootprint n x)

def Kx {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) : Op (Recorded n) :=
  recordedHamiltonian n Ω Δ + ∑ α ∈ Gx E x, E.term α

def Khat {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) : Op (Recorded n) :=
  fun i j => if i.1 = j.1 then Kx E Ω Δ i.1 i j else 0

def compress {n : ℕ} (K : Op (Recorded n)) : Op (Retained n) :=
  fun u v => K ((fun _ => false), ((fun _ => false), u)) ((fun _ => false), ((fun _ => false), v))

def rootSet (n : ℕ) : Finset (Auxiliary n) := rootCarrier n 0 ∪ rootCarrier n (length n)

def rootVac (n : ℕ) : Op (Retained n) :=
  Matrix.diagonal fun u => if ∀ q ∈ rootSet n, u.1 q = false then 1 else 0

def Kid {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) : Op (Retained n) :=
  rootVac n * compress (realizedHamiltonian E Ω Δ) * rootVac n

def Kidx {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) : Op (Retained n) :=
  rootVac n * compress (Kx E Ω Δ x) * rootVac n

def cleanVec {n : ℕ} (D : Database n) : Retained n → ℂ := ket ((fun _ => false), D)

def Xi {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (D : Database n) (k : ℕ) : Retained n → ℂ :=
  evolve (Kid E Ω Δ) (k * (Real.pi / Ω)) *ᵥ cleanVec D

def setOp {q : Type} [Fintype q] [DecidableEq q] (S : Finset q) (c : q → Bool) : Op (q → Bool) :=
  fun u u' => if (∀ s ∈ S, u s = c s) ∧ u' = (fun s => if s ∈ S then false else u s) then 1 else 0

def endCarrier (n : ℕ) : AuxBasis n := fun q => match q with
  | .inl ⟨j,v,s⟩ => decide (j.val = length n ∧ v = (fun _ => false) ∧ s = 0)
  | _ => false

def auxLift {n : ℕ} (A : Op (AuxBasis n)) : Op (Logical n × Retained n) :=
  fun i j => if i.1 = j.1 ∧ i.2.2 = j.2.2 then A i.2.1 j.2.1 else 0

def P0 (n : ℕ) : Op (Logical n × Retained n) := auxLift (setOp (rootCarrier n 0) (startCarrier n))
def FL (n : ℕ) : Op (Logical n × Retained n) := auxLift (setOp (rootSet n) (endCarrier n))

def Mop {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) : Matrix (Recorded n) (Logical n × Retained n) ℂ :=
  evolve (realizedHamiltonian E Ω Δ) (Real.pi / Ω) * recordEncoding n * P0 n

def Gop (n : ℕ) : Matrix (Recorded n) (Logical n × Retained n) ℂ := recordEncoding n * FL n

def Ch (n : ℕ) : Map (Recorded n) (Logical n × Retained n) :=
  fun X => extend (resetRetained n) (recordedDecode n X)

def lift {R a b : Type} [Fintype a] (M : Matrix b a ℂ) (φ : R × a → ℂ) : R × b → ℂ :=
  fun i => ∑ j, M i.2 j * φ (i.1, j)

def sigmaD {n : ℕ} (D : Database n) (l : Logical n) : Logical n := (l.1, xor l.2 (D l.1))

def gphase {n : ℕ} (Ω Δ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((phase (length n) - Real.pi / Ω * ((n+2 : ℕ) : ℝ) * Δ : ℝ) : ℂ))

lemma herm_list_sum {a : Type} (l : List (Op a)) (h : ∀ M ∈ l, M.IsHermitian) :
    l.sum.IsHermitian := by
  induction l with
  | nil => simp [Matrix.IsHermitian]
  | cons M t ih =>
    rw [List.sum_cons]
    exact (h M (by simp)).add (ih (fun N hN => h N (by simp [hN])))

lemma herm_interaction {n : ℕ} (Ω : ℝ) (j : ℕ) (t : Transition n) :
    (interaction n Ω j t).IsHermitian := by
  unfold interaction Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_ofReal, add_comm]

lemma herm_hamiltonian (n : ℕ) (Ω : ℝ) : (hamiltonian n Ω).IsHermitian := by
  unfold hamiltonian
  apply herm_list_sum
  intro M hM
  simp only [List.mem_map] at hM
  obtain ⟨j, -, rfl⟩ := hM
  apply herm_list_sum
  intro N hN
  simp only [List.mem_map] at hN
  obtain ⟨t, -, rfl⟩ := hN
  exact herm_interaction Ω j t

lemma herm_number {n : ℕ} (q : Qubit n) : (number q).IsHermitian := by
  ext u v
  simp only [number, onQubit, Matrix.conjTranspose_apply]
  by_cases h1 : ∀ r, r ≠ q → u r = v r
  · have h2 : ∀ r, r ≠ q → v r = u r := fun r hr => (h1 r hr).symm
    rw [if_pos h2, if_pos h1]
    simp only [outer, ket]
    split_ifs <;> simp
  · have h2 : ¬ ∀ r, r ≠ q → v r = u r := fun h => h1 (fun r hr => (h r hr).symm)
    rw [if_neg h2, if_neg h1]; simp

lemma herm_pinning (n : ℕ) (Δ : ℝ) : (pinning n Δ).IsHermitian := by
  classical
  unfold pinning Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  convert rfl using 1
  apply Finset.sum_congr rfl; intro q _
  rw [Matrix.conjTranspose_smul, (herm_number q).eq]
  congr 1
  rw [Complex.star_def]; simp [Complex.conj_ofReal]

lemma herm_physH (n : ℕ) (Ω Δ : ℝ) : (physicalHamiltonian n Ω Δ).IsHermitian :=
  (herm_hamiltonian n Ω).add (herm_pinning n Δ)

lemma herm_recH (n : ℕ) (Ω Δ : ℝ) : (recordedHamiltonian n Ω Δ).IsHermitian := by
  ext i j
  simp only [recordedHamiltonian, Matrix.conjTranspose_apply, fullMatrix]
  by_cases h : i.1 = j.1
  · simp only [h, if_true]
    exact congrFun (congrFun (herm_physH n Ω Δ) _) _
  · have h' : ¬ j.1 = i.1 := fun e => h e.symm
    simp [h, h']

lemma herm_sum_terms {n : ℕ} (E : StaticErrors n) (s : Finset (Fin E.count)) :
    (∑ α ∈ s, E.term α).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun α _ => E.hermitian α)

lemma herm_realized {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) :
    (realizedHamiltonian E Ω Δ).IsHermitian :=
  (herm_recH n Ω Δ).add (by simpa using herm_sum_terms E Finset.univ)

lemma herm_Kx {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) : (Kx E Ω Δ x).IsHermitian :=
  (herm_recH n Ω Δ).add (herm_sum_terms E _)

lemma herm_Khat {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) : (Khat E Ω Δ).IsHermitian := by
  ext i j
  simp only [Khat, Matrix.conjTranspose_apply]
  by_cases h : i.1 = j.1
  · simp only [h, if_true]
    rw [← h]
    exact congrFun (congrFun (herm_Kx E Ω Δ i.1) i) j
  · have h' : ¬ j.1 = i.1 := fun e => h e.symm
    simp [h, h']

lemma herm_compress {n : ℕ} (K : Op (Recorded n)) (hK : K.IsHermitian) : (compress K).IsHermitian := by
  ext u v
  simp only [compress, Matrix.conjTranspose_apply]
  exact congrFun (congrFun hK _) _

lemma herm_rootVac (n : ℕ) : (rootVac n).IsHermitian := by
  unfold rootVac
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1; funext u
  by_cases h : ∀ q ∈ rootSet n, u.1 q = false
  · simp only [Pi.star_apply]; rw [if_pos h]; simp
  · simp only [Pi.star_apply]; rw [if_neg h]; simp

lemma rootVac_idem (n : ℕ) : rootVac n * rootVac n = rootVac n := by
  unfold rootVac
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext u
  by_cases h : ∀ q ∈ rootSet n, u.1 q = false
  · rw [if_pos h]; simp
  · rw [if_neg h]; simp

lemma herm_sandwich {a : Type} [Fintype a] (P K : Op a) (hP : P.IsHermitian) (hK : K.IsHermitian) :
    (P * K * P).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq, hK.eq, Matrix.mul_assoc]

lemma herm_Kid {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) : (Kid E Ω Δ).IsHermitian :=
  herm_sandwich _ _ (herm_rootVac n) (herm_compress _ (herm_realized E Ω Δ))

lemma herm_Kidx {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (x : Address n) : (Kidx E Ω Δ x).IsHermitian :=
  herm_sandwich _ _ (herm_rootVac n) (herm_compress _ (herm_Kx E Ω Δ x))

def vnorm {a : Type} [Fintype a] (v : a → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖^2)

lemma vsq_eq {a : Type} [Fintype a] (w : a → ℂ) : ((∑ i, ‖w i‖^2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
  push_cast
  unfold dotProduct
  apply Finset.sum_congr rfl; intro i _
  rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

lemma vnorm_unitary {a : Type} [Fintype a] [DecidableEq a] (U : Op a) (hU : U.conjTranspose * U = 1)
    (v : a → ℂ) : vnorm (U *ᵥ v) = vnorm v := by
  unfold vnorm; congr 1
  have h : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [← vsq_eq, ← vsq_eq] at h
  exact_mod_cast h

lemma evolve_unitary {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (hA : A.IsHermitian) (t : ℝ) :
    (evolve A t).conjTranspose * evolve A t = 1 :=
  (matrix_exp_toolkit.2.1 A t hA).1

lemma Xi_props {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) (D : Database n) (k : ℕ) :
    vnorm (Xi E Ω Δ D k) = 1 ∧ ∀ u, Xi E Ω Δ D k u ≠ 0 → ∀ q ∈ rootSet n, u.1 q = false := by
  constructor
  · unfold Xi
    rw [vnorm_unitary _ (evolve_unitary _ (herm_Kid E Ω Δ) _)]
    unfold vnorm cleanVec ket
    rw [Finset.sum_eq_single ((fun _ => false), D)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · have hc : Kid E Ω Δ * rootVac n = rootVac n * Kid E Ω Δ := by
      unfold Kid
      simp only [Matrix.mul_assoc, rootVac_idem]
      rw [← Matrix.mul_assoc (rootVac n) (rootVac n), rootVac_idem]
    have hcomm := matrix_exp_toolkit.2.2.2.1 (Kid E Ω Δ) (rootVac n) (k * (Real.pi / Ω)) hc
    have hvac : rootVac n *ᵥ cleanVec D = cleanVec D := by
      funext u
      simp only [rootVac, Matrix.mulVec_diagonal, cleanVec, ket]
      by_cases hu : u = ((fun _ => false), D)
      · subst hu; simp [rootSet]
      · simp [hu]
    have hfix : rootVac n *ᵥ Xi E Ω Δ D k = Xi E Ω Δ D k := by
      unfold Xi
      rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hvac]
    intro u hu
    rw [← hfix] at hu
    simp only [rootVac, Matrix.mulVec_diagonal] at hu
    by_contra hcon
    rw [if_neg hcon] at hu
    simp at hu

lemma tn_zero {a : Type} [Fintype a] [DecidableEq a] : WildeQIT.traceNorm (0 : Op a) = 0 := by
  have := trace_norm_toolkit.2.1 (0:ℂ) (0 : Op a)
  simpa using this

lemma tn_sum {a ι : Type} [Fintype a] [DecidableEq a] (s : Finset ι) (X : ι → Op a) :
    WildeQIT.traceNorm (∑ k ∈ s, X k) ≤ ∑ k ∈ s, WildeQIT.traceNorm (X k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tn_zero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (trace_norm_toolkit.1 _ _).trans (by linarith)

open scoped MatrixOrder in
theorem pure_reduction {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Λ : Op a → Op b) (hadd : ∀ X Y, Λ (X + Y) = Λ X + Λ Y) (ε : ℝ)
    (h : ∀ v : a → ℂ, WildeQIT.traceNorm (Λ (Matrix.vecMulVec v (star v))) ≤ ε * (vnorm v)^2)
    (η : Op a) (hη : WildeQIT.IsDensityOperator η) : WildeQIT.traceNorm (Λ η) ≤ ε := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hη.1.nonneg
  let v : a → (a → ℂ) := fun k i => star (B k i)
  have hdec : η = ∑ k, Matrix.vecMulVec (v k) (star (v k)) := by
    rw [hB]; ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, v, Matrix.sum_apply, Matrix.star_apply]
  have h0 : Λ 0 = 0 := by
    have := hadd 0 0; simp at this; exact this
  have hsum : ∀ s : Finset a, Λ (∑ k ∈ s, Matrix.vecMulVec (v k) (star (v k))) =
      ∑ k ∈ s, Λ (Matrix.vecMulVec (v k) (star (v k))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hadd, ih]
  have htr : ∑ k, (vnorm (v k))^2 = 1 := by
    have ht := hη.2
    rw [hdec] at ht
    have e : ∀ k, (vnorm (v k))^2 = ∑ i, ‖v k i‖^2 := fun k => Real.sq_sqrt (by positivity)
    simp only [e]
    have : ((∑ k, ∑ i, ‖v k i‖^2 : ℝ) : ℂ) = 1 := by
      rw [← ht, Matrix.trace_sum]
      push_cast
      apply Finset.sum_congr rfl; intro k _
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
      apply Finset.sum_congr rfl; intro i _
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    exact_mod_cast this
  rw [hdec, hsum]
  calc WildeQIT.traceNorm (∑ k, Λ (Matrix.vecMulVec (v k) (star (v k))))
      ≤ ∑ k, WildeQIT.traceNorm (Λ (Matrix.vecMulVec (v k) (star (v k)))) := tn_sum _ _
    _ ≤ ∑ k, ε * (vnorm (v k))^2 := Finset.sum_le_sum (fun k _ => h (v k))
    _ = ε := by rw [← Finset.mul_sum, htr, mul_one]

end ScalablePassiveQRAM.Device.STAT


