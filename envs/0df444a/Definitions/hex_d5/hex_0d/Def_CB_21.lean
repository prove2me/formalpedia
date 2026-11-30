-- Prove2me | Definitions.hex_d5.hex_0d.Def_CB_21
-- name    : CB_21
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:09:03.460322+00:00
-- url     : https://prove2.me/theorems/d50d595b-b0fc-568d-ba94-678fca80d3d2
-- title:
--   Coordinating Boundaries library, part 21
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.LPS.Spec`, `Solutions.LPS.PT`, `Solutions.LPS.Main`, `Stub:CoordBoundaries.Throughput.LPS.exists_solver` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`, `Definitions.Def_CB_20`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Theorems.hex_59.hex_17.Thm_Lax109476Proofs_RamUniformSolver_exists_exact_polynomial_time_solver
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_7b.hex_e3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_Binary
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_da.hex_a7.Def_CB_20

section
open Classical
namespace CoordBoundaries.Throughput.LPS
open Lax109476.LinearProgram Lax109476.RationalCertificates Lax109476.RationalEncoding
  Lax109476.FarkasCertificate Lax109476.RecessionDirection
def encZ (z : ℤ) : List ℕ := [if z < 0 then 1 else 0, z.natAbs, 1]
def encIn (x : List (List ℤ) × List ℤ × List ℤ) : List ℕ :=
  [x.1.length, x.2.2.length] ++ x.1.flatten.flatMap encZ ++ x.2.1.flatMap encZ ++
    x.2.2.flatMap encZ
def dec (n : ℕ) (out : List ℕ) : Option (List (ℕ × ℕ)) :=
  if out.headD 1 = 0 then
    some ((List.range n).map fun j => (out.getD (2 + 3 * j) 0, out.getD (3 + 3 * j) 0))
  else none
noncomputable def solveL : List ℕ → List ℕ :=
  Classical.choose Lax109476Proofs.RamUniformSolver.exists_exact_polynomial_time_solver
theorem solveL_ram : Lax759944.RamPolytime.RamPolytime solveL :=
  (Classical.choose_spec Lax109476Proofs.RamUniformSolver.exists_exact_polynomial_time_solver).1
theorem solveL_spec (m n : ℕ) (P : Program ℚ m n) :
    ∃ cert : Certificate m n, solveL (encodeProgram P) = encodeCertificate cert ∧
      IsValidCertificate P cert :=
  (Classical.choose_spec Lax109476Proofs.RamUniformSolver.exists_exact_polynomial_time_solver).2 m n P
noncomputable def lpF (x : List (List ℤ) × List ℤ × List ℤ) : Option (List (ℕ × ℕ)) :=
  dec x.2.2.length (solveL (encIn x))
def toProg (A : List (List ℤ)) (b c : List ℤ) : Program ℚ A.length c.length where
  A i j := (((A[i]).getD j 0 : ℤ) : ℚ)
  b i := ((b.getD i 0 : ℤ) : ℚ)
  c j := ((c.getD j 0 : ℤ) : ℚ)
theorem ofFn_getD_eq_map {α β : Type} (l : List α) (d : α) (g : α → β) {n : ℕ} (h : l.length = n) :
    List.ofFn (fun i : Fin n => g (l.getD i d)) = l.map g := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp
theorem encodeRational_int (z : ℤ) : encodeRational (z : ℚ) = encZ z := by
  by_cases h : z < 0 <;> simp [encodeRational, encZ, h]
theorem encodeProgram_toProg (A : List (List ℤ)) (b c : List ℤ)
    (hrows : ∀ row ∈ A, row.length = c.length) (hb : b.length = A.length) :
    encodeProgram (toProg A b c) = encIn (A, b, c) := by
  have hA : (List.ofFn fun i : Fin A.length => List.ofFn ((toProg A b c).A i)) =
      A.map (fun row => row.map (fun z : ℤ => (z : ℚ))) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, toProg]
      exact ofFn_getD_eq_map _ _ _ (hrows _ (List.getElem_mem _))
  have hbv : encodeVector (toProg A b c).b = b.flatMap encZ := by
    unfold encodeVector
    simp only [toProg]
    rw [ofFn_getD_eq_map b 0 (fun z : ℤ => (z : ℚ)) hb]
    simp [List.flatMap_map, encodeRational_int]
  have hcv : encodeVector (toProg A b c).c = c.flatMap encZ := by
    unfold encodeVector
    simp only [toProg]
    rw [ofFn_getD_eq_map c 0 (fun z : ℤ => (z : ℚ)) rfl]
    simp [List.flatMap_map, encodeRational_int]
  unfold encodeProgram encIn
  rw [hA, hbv, hcv]
  rw [← List.map_flatten, List.flatMap_map]
  congr 3
theorem getD_flatMap3 {α : Type} (g : α → List ℕ) (hg : ∀ a, (g a).length = 3) :
    ∀ (L : List α) (w : List ℕ) (j k : ℕ) (hj : j < L.length), k < 3 →
      (L.flatMap g ++ w).getD (3 * j + k) 0 = (g L[j]).getD k 0
  | [], _, _, _, hj, _ => absurd hj (by simp)
  | a :: L, w, j, k, hj, hk => by
    cases j with
    | zero =>
      simp only [List.flatMap_cons, List.append_assoc, Nat.mul_zero, Nat.zero_add,
        List.getElem_cons_zero]
      rw [List.getD_append _ _ _ _ (by rw [hg]; exact hk)]
    | succ j =>
      have hj' : j < L.length := by simpa using hj
      simp only [List.flatMap_cons, List.append_assoc, List.getElem_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by rw [hg]; omega)]
      rw [hg, show 3 * (j + 1) + k - 3 = 3 * j + k by omega]
      exact getD_flatMap3 g hg L w j k hj' hk
theorem dot_ofFn {n : ℕ} (u v : Fin n → ℚ) :
    dot (List.ofFn u) (List.ofFn v) = ∑ j, u j * v j := by
  unfold dot
  have : List.zipWith (· * ·) (List.ofFn u) (List.ofFn v) = List.ofFn (fun j => u j * v j) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [this, List.sum_ofFn]
def vec {n : ℕ} (l : List ℚ) (h : l.length = n) : Fin n → ℚ := fun j => l[j]'(by rw [h]; exact j.2)
theorem ofFn_vec {n : ℕ} (l : List ℚ) (h : l.length = n) : List.ofFn (vec l h) = l := by
  subst h; exact List.ofFn_getElem
theorem row_ofFn (A : List (List ℤ)) (b c : List ℤ) (hrows : ∀ row ∈ A, row.length = c.length)
    (i : Fin A.length) :
    (A[i]).map (fun z : ℤ => (z : ℚ)) = List.ofFn ((toProg A b c).A i) := by
  simp only [toProg]
  exact (ofFn_getD_eq_map _ _ _ (hrows _ (List.getElem_mem _))).symm
theorem c_ofFn (A : List (List ℤ)) (b c : List ℤ) :
    c.map (fun z : ℤ => (z : ℚ)) = List.ofFn ((toProg A b c).c) := by
  simp only [toProg]
  exact (ofFn_getD_eq_map _ _ _ rfl).symm
theorem feas_iff (A : List (List ℤ)) (b c : List ℤ) (hrows : ∀ row ∈ A, row.length = c.length)
    (x : List ℚ) (hx : x.length = c.length) :
    Feas A b c.length x ↔ PrimalFeasible (toProg A b c) (vec x hx) := by
  constructor
  · rintro ⟨-, hnn, hrow⟩
    refine ⟨fun j => hnn _ (List.getElem_mem _), fun i => ?_⟩
    have := hrow i i.2
    rw [show A[(i : ℕ)] = A[i] from rfl, row_ofFn A b c hrows i, ← ofFn_vec x hx, dot_ofFn] at this
    simpa [rowValue, toProg] using this
  · rintro ⟨hnn, hrow⟩
    refine ⟨hx, fun v hv => ?_, fun i hi => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact hnn ⟨j, by rw [← hx]; exact hj⟩
    · have := hrow ⟨i, hi⟩
      rw [show A[i] = A[(⟨i, hi⟩ : Fin A.length)] from rfl, row_ofFn A b c hrows ⟨i, hi⟩,
        ← ofFn_vec x hx, dot_ofFn]
      simpa [rowValue, toProg] using this
theorem obj_eq (A : List (List ℤ)) (b c : List ℤ) (x : List ℚ) (hx : x.length = c.length) :
    dot (c.map (fun z : ℤ => (z : ℚ))) x = primalValue (toProg A b c) (vec x hx) := by
  conv_lhs => rw [c_ofFn A b c, ← ofFn_vec x hx]
  rw [dot_ofFn]
  simp [primalValue, toProg]
theorem weak_duality {m n : ℕ} (P : Program ℚ m n) (x : Fin n → ℚ) (y : Fin m → ℚ)
    (hx : PrimalFeasible P x) (hy : DualFeasible P y) : primalValue P x ≤ dualValue P y := by
  unfold primalValue dualValue
  calc ∑ j, P.c j * x j ≤ ∑ j, columnValue P y j * x j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hy.2 j) (hx.1 j)
    _ = ∑ i, y i * rowValue P x i := by
        unfold columnValue rowValue
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i, P.b i * y i := Finset.sum_le_sum fun i _ => by
        rw [mul_comm (P.b i)]; exact mul_le_mul_of_nonneg_left (hx.2 i) (hy.1 i)
theorem no_infeasible {m n : ℕ} (P : Program ℚ m n) (x : Fin n → ℚ) (y : Fin m → ℚ)
    (hx : PrimalFeasible P x) (hy : IsInfeasibilityCertificate P y) : False := by
  have h1 : (0 : ℚ) ≤ ∑ j, columnValue P y j * x j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hy.2.1 j) (hx.1 j)
  have h2 : ∑ j, columnValue P y j * x j = ∑ i, y i * rowValue P x i := by
    unfold columnValue rowValue
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ i, y i * rowValue P x i ≤ dualValue P y := by
    unfold dualValue
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm (P.b i)]; exact mul_le_mul_of_nonneg_left (hx.2 i) (hy.1 i)
  have := hy.2.2
  linarith
theorem no_unbounded {m n : ℕ} (P : Program ℚ m n) (x d : Fin n → ℚ) (M : ℚ)
    (hx : PrimalFeasible P x) (hd : IsImprovingDirection P d)
    (hM : ∀ x', PrimalFeasible P x' → primalValue P x' ≤ M) : False := by
  set t : ℚ := (|M - primalValue P x| + 1) / primalValue P d with ht
  have hpd := hd.2.2
  have htpos : 0 ≤ t := div_nonneg (by positivity) hpd.le
  have hfeas : PrimalFeasible P (fun j => x j + t * d j) := by
    refine ⟨fun j => add_nonneg (hx.1 j) (mul_nonneg htpos (hd.1 j)), fun i => ?_⟩
    have : rowValue P (fun j => x j + t * d j) i = rowValue P x i + t * rowValue P d i := by
      unfold rowValue; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    nlinarith [hx.2 i, hd.2.1 i]
  have hval : primalValue P (fun j => x j + t * d j) = primalValue P x + t * primalValue P d := by
    unfold primalValue; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h1 := hM _ hfeas
  rw [hval, ht, div_mul_cancel₀ _ hpd.ne'] at h1
  have := le_abs_self (M - primalValue P x)
  linarith
theorem dec_cert {n m : ℕ} (x : Fin n → ℚ) (y : Fin m → ℚ) (hx : ∀ j, 0 ≤ x j) :
    dec n (encodeCertificate (Certificate.optimal x y)) =
      some (List.ofFn fun j => ((x j).num.natAbs, (x j).den)) := by
  unfold dec encodeCertificate
  simp only [List.singleton_append, List.cons_append, List.nil_append, List.headD_cons, if_true, Option.some.injEq]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hj : j < (List.ofFn x).length := by simpa using h2
    have e1 : (0 :: (encodeVector x ++ encodeVector y)).getD (2 + 3 * j) 0 =
        (encodeVector x ++ encodeVector y).getD (3 * j + 1) 0 := by
      rw [show 2 + 3 * j = (3 * j + 1) + 1 by omega]; rfl
    have e2 : (0 :: (encodeVector x ++ encodeVector y)).getD (3 + 3 * j) 0 =
        (encodeVector x ++ encodeVector y).getD (3 * j + 2) 0 := by
      rw [show 3 + 3 * j = (3 * j + 2) + 1 by omega]; rfl
    rw [e1, e2]
    unfold encodeVector
    rw [getD_flatMap3 encodeRational (fun _ => rfl) _ _ j 1 hj (by norm_num),
      getD_flatMap3 encodeRational (fun _ => rfl) _ _ j 2 hj (by norm_num)]
    simp [encodeRational]
theorem toQ_cert {n : ℕ} (x : Fin n → ℚ) (hx : ∀ j, 0 ≤ x j) :
    toQ (List.ofFn fun j => ((x j).num.natAbs, (x j).den)) = List.ofFn x := by
  unfold toQ
  rw [List.map_ofFn]
  congr 1
  funext j
  simp only [Function.comp_apply]
  have h0 : 0 ≤ (x j).num := Rat.num_nonneg.mpr (hx j)
  rw [show (((x j).num.natAbs : ℕ) : ℚ) = ((x j).num : ℚ) by
    rw [Nat.cast_natAbs, abs_of_nonneg h0]]
  exact Rat.num_div_den (x j)
theorem lpF_spec : SolverSpec lpF := by
  intro A b c hrows hb ⟨x0, hx0⟩ ⟨M, hM⟩
  obtain ⟨cert, hsol, hval⟩ := solveL_spec _ _ (toProg A b c)
  rw [encodeProgram_toProg A b c hrows hb] at hsol
  have hx0l : x0.length = c.length := hx0.1
  have hpf0 := (feas_iff A b c hrows x0 hx0l).1 hx0
  cases cert with
  | infeasible y => exact (no_infeasible _ _ y hpf0 hval).elim
  | unbounded x d =>
    refine (no_unbounded _ x d M hval.1 hval.2 fun x' hx' => ?_).elim
    have hl : (List.ofFn x').length = c.length := by simp
    have := hM (List.ofFn x') ((feas_iff A b c hrows _ hl).2 (by
      have : vec (List.ofFn x') hl = x' := by funext j; simp [vec]
      rw [this]; exact hx'))
    rw [obj_eq A b c _ hl] at this
    have e : vec (List.ofFn x') hl = x' := by funext j; simp [vec]
    rwa [e] at this
  | optimal x y =>
    obtain ⟨hpx, hdy, heq⟩ := hval
    refine ⟨List.ofFn fun j => ((x j).num.natAbs, (x j).den), ?_, ?_, ?_, ?_⟩
    · unfold lpF; simp only; rw [hsol]; exact dec_cert x y hpx.1
    · intro e he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      exact (x j).den_pos
    · rw [toQ_cert x hpx.1]
      have hl : (List.ofFn x).length = c.length := by simp
      have e : vec (List.ofFn x) hl = x := by funext j; simp [vec]
      rw [feas_iff A b c hrows _ hl, e]; exact hpx
    · intro x' hx'
      rw [toQ_cert x hpx.1]
      have hl : (List.ofFn x).length = c.length := by simp
      have e : vec (List.ofFn x) hl = x := by funext j; simp [vec]
      rw [obj_eq A b c x' hx'.1, obj_eq A b c _ hl, e, heq]
      exact weak_duality _ _ y ((feas_iff A b c hrows x' hx'.1).1 hx') hdy
end CoordBoundaries.Throughput.LPS
end
section
open Classical Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
namespace CoordBoundaries.Throughput.LPS
abbrev encInp : List (List ℤ) × List ℤ × List ℤ ↪ List Bool :=
  encPair (encList (encList encIntBin)) (encPair (encList encIntBin) (encList encIntBin))
theorem encZ_pt : ComputableTidilyInPolyTime encZ encIntBin (encList encNat) := by
  unfold encZ
  fun_prop
@[fun_prop]
theorem encZ_pt' {γ : Type} {e : γ ↪ List Bool} {f : γ → ℤ}
    (hf : ComputableTidilyInPolyTime f e encIntBin) :
    ComputableTidilyInPolyTime (fun a => encZ (f a)) e (encList encNat) := encZ_pt.comp hf
theorem lenBin {α γ : Type} {encA : α ↪ List Bool} {e : γ ↪ List Bool} {f : γ → List α}
    (hf : ComputableTidilyInPolyTime f e (encList encA)) :
    ComputableTidilyInPolyTime (fun a => (f a).length) e encNat :=
  unary_to_binary.comp ((length_list encA).comp hf)
theorem encIn_pt : ComputableTidilyInPolyTime encIn encInp (encList encNat) := by
  unfold encIn
  have h1 : ComputableTidilyInPolyTime (fun x : List (List ℤ) × List ℤ × List ℤ => x.1.length)
      encInp encNat := lenBin (encA := encList encIntBin) (fst _ _)
  have h2 : ComputableTidilyInPolyTime (fun x : List (List ℤ) × List ℤ × List ℤ => x.2.2.length)
      encInp encNat := lenBin (encA := encIntBin) ((snd _ _).comp (snd _ _))
  have h3 : ComputableTidilyInPolyTime (fun x : List (List ℤ) × List ℤ × List ℤ => x.1.flatten)
      encInp (encList encIntBin) := (flatten encIntBin).comp (fst _ _)
  fun_prop
theorem dec_pt : ComputableTidilyInPolyTime (fun p : ℕ × List ℕ => dec p.1 p.2)
    (encPair encUnary (encList encNat)) (encOption (encList (encPair encNat encNat))) := by
  unfold dec
  fun_prop
theorem lpF_polytime : ComputableInPolyTime lpF encInp (encOption (encList (encPair encNat encNat))) := by
  have hs := (LaxBridge.ramPolytime_computable solveL solveL_ram).tidy
  have he := encIn_pt
  have hd := dec_pt
  have hl : ComputableTidilyInPolyTime (fun x : List (List ℤ) × List ℤ × List ℤ => x.2.2.length)
      encInp encUnary := by fun_prop
  have h := hd.comp (hl.prod (hs.comp he))
  exact ComputableInPolyTime.of_tidy (by unfold lpF; simpa [Function.comp_def] using h)
end CoordBoundaries.Throughput.LPS
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LPS
theorem exists_solver_proof : ∃ f : List (List ℤ) × List ℤ × List ℤ → Option (List (ℕ × ℕ)),
    ComputableInPolyTime f
      (encPair (encList (encList encIntBin)) (encPair (encList encIntBin) (encList encIntBin)))
      (encOption (encList (encPair encNat encNat))) ∧ SolverSpec f :=
  ⟨lpF, lpF_polytime, lpF_spec⟩
end CoordBoundaries.Throughput.LPS
#print axioms CoordBoundaries.Throughput.LPS.exists_solver_proof
#print axioms CoordBoundaries.Throughput.LPS.lpF_spec
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LPS
theorem exists_solver : ∃ f : List (List ℤ) × List ℤ × List ℤ → Option (List (ℕ × ℕ)),
    ComputableInPolyTime f
      (encPair (encList (encList encIntBin)) (encPair (encList encIntBin) (encList encIntBin)))
      (encOption (encList (encPair encNat encNat))) ∧ SolverSpec f := by
  first
  | exact @CoordBoundaries.Throughput.LPS.exists_solver_proof
  | exact CoordBoundaries.Throughput.LPS.exists_solver_proof
  | (apply CoordBoundaries.Throughput.LPS.exists_solver_proof <;> assumption)
end CoordBoundaries.Throughput.LPS
end


