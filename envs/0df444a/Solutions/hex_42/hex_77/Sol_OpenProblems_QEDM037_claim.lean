-- Prove2me | solution 1 for OpenProblems.QEDM037.claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Marshall
-- created : 2026-12-11T04:15:56.977481+00:00
-- url     : https://prove2.me/submissions/69594359-1e45-4ede-8d6f-5e715f274fed
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_76.hex_6a.Def_QED_M037
import Theorems.hex_0f.hex_a7.Thm_OpenProblems_QEDM037_linearAdviceHardSlices

open OpenProblems.QEDM037

namespace QEDAdviceRestriction

-- The first three gates produce the complement of input zero and the two constants.
private def constants (n : ℕ) : List Gate :=
  [⟨.notG, 0, 0⟩, ⟨.andG, 0, n⟩, ⟨.orG, 0, n⟩]

-- Keep each live input wire, hardwire each advice bit, and shift gate outputs.
private def wire (n : ℕ) (a : List Bool) (i : ℕ) : ℕ :=
  if i < n then i else if i < n + a.length then
    if a.getD (i-n) false then n+2 else n+1
  else n+3+(i-(n+a.length))

private def translate (n : ℕ) (a : List Bool) (g : Gate) : Gate :=
  ⟨g.op, wire n a g.a, wire n a g.b⟩

private lemma read_left (u v : List Bool) (i : ℕ) (hi : i < u.length) :
    (u ++ v).getD i false = u.getD i false := by
  simp [List.getD, List.getElem?_append_left hi]

private lemma read_right (u v : List Bool) (i : ℕ) (hi : u.length ≤ i) :
    (u ++ v).getD i false = v.getD (i-u.length) false := by
  simp [List.getD, List.getElem?_append_right hi]

private lemma read_wire (x a t : List Bool) (b : Bool) (i : ℕ) :
    ((x ++ [b,false,true]) ++ t).getD (wire x.length a i) false =
      ((x ++ a) ++ t).getD i false := by
  by_cases h₁ : i < x.length
  · simp only [wire, if_pos h₁, List.append_assoc]
    rw [read_left _ _ _ h₁, read_left _ _ _ h₁]
  by_cases h₂ : i < x.length + a.length
  · simp only [wire, if_neg h₁, if_pos h₂, List.append_assoc]
    rw [read_right x _ i (by omega), read_left a t _ (by omega)]
    cases a.getD (i-x.length) false <;> simp [List.getD]
  · simp only [wire, if_neg h₁, if_neg h₂]
    rw [read_right (x ++ [b,false,true]) _ _ (by simp), read_right (x ++ a) _ _ (by simp; omega)]
    simp

private lemma wire_lt {n i j : ℕ} (a : List Bool) (hi : i < n+a.length+j) :
    wire n a i < n+3+j := by
  unfold wire
  split
  · omega
  · split
    · split <;> omega
    · omega

private lemma eval_constants (x : List Bool) (hx : 0 < x.length) :
    evalWires x (constants x.length) = x ++ [!(x.getD 0 false),false,true] := by
  simp only [constants, evalWires, List.foldl_cons, List.foldl_nil, Gate.apply,
    List.append_assoc]
  rw [read_left x _ 0 hx, read_right x _ x.length (by omega)]
  simp only [Nat.sub_self, List.getD_cons_zero]
  rw [read_left x _ 0 hx, read_right x _ x.length (by omega)]
  cases x.getD 0 false <;> simp [List.getD]

private lemma run_translate (x a : List Bool) (b : Bool) (C : List Gate) (p : List Bool) :
    ∃ t : List Bool,
      evalWires ((x ++ a) ++ p) C = (x ++ a) ++ t ∧
      evalWires ((x ++ [b,false,true]) ++ p) (C.map (translate x.length a)) =
        (x ++ [b,false,true]) ++ t := by
  induction C generalizing p with
  | nil => exact ⟨p,rfl,rfl⟩
  | cons g C ih =>
    let u := (x ++ a) ++ p
    let v := g.apply (u.getD g.a false) (u.getD g.b false)
    obtain ⟨t,ho,hn⟩ := ih (p ++ [v])
    refine ⟨t, ?_, ?_⟩
    · simpa only [evalWires, List.foldl_cons, List.append_assoc, u, v] using ho
    · simp only [List.map_cons, evalWires, List.foldl_cons]
      have hv : (translate x.length a g).apply
          (((x ++ [b,false,true]) ++ p).getD (wire x.length a g.a) false)
          (((x ++ [b,false,true]) ++ p).getD (wire x.length a g.b) false) = v := by
        rw [read_wire, read_wire]
        rfl
      change evalWires (((x ++ [b,false,true]) ++ p) ++ [_]) _ = _
      rw [show (translate x.length a g).a = wire x.length a g.a from rfl,
        show (translate x.length a g).b = wire x.length a g.b from rfl, hv, List.append_assoc]
      exact hn

private lemma wf_append {n : ℕ} {A C : List Gate}
    (hA : WellFormed n A) (hC : WellFormed (n + A.length) C) :
    WellFormed n (A ++ C) := by
  intro i
  change (A ++ C)[i.val].a < n + i.val ∧ (A ++ C)[i.val].b < n + i.val
  by_cases hi : i.val < A.length
  · simpa [List.getElem_append_left hi] using hA ⟨i.val, hi⟩
  · have hlt : i.val < A.length + C.length := by simpa using i.isLt
    have hc := hC ⟨i.val - A.length, by omega⟩
    change C[i.val - A.length].a < _ ∧ C[i.val - A.length].b < _ at hc
    rw [List.getElem_append_right (by omega : A.length ≤ i.val)]
    have he : n + A.length + (i.val - A.length) = n + i.val := by omega
    simpa only [he] using hc

private lemma wf_constants (n : ℕ) (hn : 0 < n) : WellFormed n (constants n) := by
  rintro ⟨i,hi⟩
  have h : i < 3 := hi
  interval_cases i <;> simp [constants,hn]

private lemma wf_translate {n : ℕ} {C : List Gate} (a : List Bool)
    (hC : WellFormed (n+a.length) C) : WellFormed (n+3) (C.map (translate n a)) := by
  intro i
  have hi : i.val < C.length := by simpa using i.isLt
  obtain ⟨ha,hb⟩ := hC ⟨i.val,hi⟩
  simpa [List.get_eq_getElem, translate] using And.intro (wire_lt a ha) (wire_lt a hb)

private lemma eval_append (x : List Bool) (A C : List Gate) :
    evalWires x (A ++ C) = evalWires (evalWires x A) C := by
  simp [evalWires, List.foldl_append]

private lemma length_eval (x : List Bool) (C : List Gate) :
    (evalWires x C).length = x.length + C.length := by
  induction C generalizing x with
  | nil => simp [evalWires]
  | cons g C ih =>
    change (evalWires (x ++ [_]) C).length = _
    rw [ih]
    simp
    omega

/-- Fixing any suffix of input bits costs at most four gates, independent of its length. -/
theorem fix_suffix (L : List Bool → Prop) (a : List Bool) {n : ℕ} (hn : 0 < n)
    {s : ℝ} (hc : HasCircuit L (n + a.length) s) :
    HasCircuit (fun x => L (x ++ a)) n (s + 4) := by
  obtain ⟨C, hC, hsize, hL⟩ := hc
  let j := n + a.length + C.length - 1
  let w := wire n a j
  let finalGate : Gate := ⟨.orG,w,w⟩
  let A := constants n ++ C.map (translate n a)
  have hlen : A.length = 3 + C.length := by simp [A,constants]; omega
  refine ⟨A ++ [finalGate], wf_append (wf_append (wf_constants n hn) (wf_translate a hC)) ?_, ?_, ?_⟩
  · have hw : w < n+3+C.length := wire_lt a (by dsimp [j]; omega)
    rintro ⟨i,hi⟩
    have : i = 0 := by simpa using hi
    subst i
    simpa [finalGate, hlen, Nat.add_assoc] using hw
  · simp only [List.length_append, hlen, List.length_singleton, Nat.cast_add]
    push_cast
    linarith
  · intro x hx
    subst n
    let b := !(x.getD 0 false)
    obtain ⟨t,ho,hr⟩ := run_translate x a b C []
    simp only [List.append_nil] at ho hr
    have hA : evalWires x A = (x ++ [b,false,true]) ++ t := by
      simpa only [A, eval_append, eval_constants x hn, b] using hr
    have hold : (evalWires (x ++ a) C).length - 1 = j := by simp [length_eval,j]
    have hbit : (evalWires x A).getD w false = circOut (x ++ a) C := by
      rw [circOut, hold, hA, ho]
      exact read_wire x a t b j
    have he : evalWires x (A ++ [finalGate]) =
        evalWires x A ++ [circOut (x ++ a) C] := by
      rw [eval_append]
      simp [evalWires,finalGate,Gate.apply] at hbit ⊢
      exact hbit
    have hout : circOut x (A ++ [finalGate]) = circOut (x ++ a) C := by
      simp [circOut, he, List.getD]
    rw [hout]
    exact hL _ (by simp)

private lemma absorb_overhead (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, m ≤ (k+1)*n →
      (2 : ℝ) ^ (η * (m : ℝ)) + 4 ≤ 2 ^ (δ * (n : ℝ)) := by
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge (4 / δ)
  refine ⟨(δ/2) / (k+1), by positivity, n₀, ?_⟩
  intro n hn m hm
  have hn' : 4 / δ ≤ (n : ℝ) := hn₀.trans (by exact_mod_cast hn)
  have hex : 2 ≤ δ / 2 * (n : ℝ) := by nlinarith [(div_le_iff₀ hδ).1 hn']
  have hm' : (m : ℝ) ≤ ((k : ℝ) + 1) * n := by exact_mod_cast hm
  have hex' : ((δ/2) / ((k : ℝ)+1)) * m ≤ δ/2 * n := by
    calc
      _ ≤ ((δ/2) / ((k : ℝ)+1)) * (((k : ℝ)+1)*n) := by gcongr
      _ = _ := by field_simp
  have hlow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hex
  have hmid := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hex'
  norm_num at hlow
  rw [show δ * (n:ℝ) = δ/2*n + δ/2*n by ring, Real.rpow_add (by norm_num)]
  nlinarith [sq_nonneg ((2:ℝ) ^ (δ/2*n) - 2)]

/-- Exponential slice hardness survives taking the advice as additional input. -/
theorem hard_joint_language (D : List Bool → Prop) (δ : ℝ) (hδ : 0 < δ) (k : ℕ)
    (hslices : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ a : List Bool, a.length ≤ k*n ∧
      ¬ HasCircuit (fun x => D (x ++ a)) n ((2 : ℝ) ^ (δ * (n : ℝ)))) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      ¬ HasCircuit D m ((2 : ℝ) ^ (η * (m : ℝ))) := by
  obtain ⟨η,hη,n₀,hbound⟩ := absorb_overhead δ hδ k
  refine ⟨η,hη,?_⟩
  intro N
  obtain ⟨n,hn,a,ha,hhard⟩ := hslices (max (max N n₀) 1)
  have hN : N ≤ n := by omega
  have hn₀ : n₀ ≤ n := by omega
  have hpos : 0 < n := by omega
  let m := n + a.length
  have hm : m ≤ (k+1)*n := by dsimp [m]; rw [Nat.add_mul]; omega
  refine ⟨m, (by dsimp [m]; omega), ?_⟩
  intro hc
  obtain ⟨C,hC,hs,hcorrect⟩ := fix_suffix D a hpos hc
  exact hhard ⟨C,hC,hs.trans (hbound n hn₀ m hm),hcorrect⟩

end QEDAdviceRestriction

theorem solution : OpenProblems.QEDM037.Claim := by
  obtain ⟨D,hD,δ,hδ,k,hslices⟩ := OpenProblems.QEDM037.linearAdviceHardSlices
  obtain ⟨η,hη,hDhard⟩ := QEDAdviceRestriction.hard_joint_language D δ hδ k hslices
  exact ⟨η,hη,D,hD,hDhard⟩
