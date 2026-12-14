-- Prove2me | solution 1 for TCS500.Atlas.TCS7526.n1_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T06:44:28.866783+00:00
-- url     : https://prove2.me/submissions/ced9d310-307f-49bc-9568-6d99e565984f

-- Probe: proves the planned child's threshold CANNOT be pinned to N = 1.
-- The statement "∀ n ≥ 1, ∃ G, Access n G ∧ ∀ perfect s, some share ≥ 2^{n/8}"
-- is FALSE: at n = 1 the access structure is forced and the "share = secret bit"
-- scheme (alphabet size 2) is perfect, with logtwo 2 = 1 < 2^{1/8}.
-- This is why the decomposition child keeps ∃ N existentially quantified.
import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

open Atlas500.B

set_option autoImplicit false

/-- Arithmetic fact: the exponent demanded by the child at n = 1 exceeds 1. -/
lemma one_lt_two_rpow_mul_one_eighth : (1:ℝ) < (2:ℝ)^((1/8:ℝ)*(1:ℕ)) := by
  have h : ((1/8:ℝ)*(1:ℕ) : ℝ) = 1/8 := by push_cast; ring
  rw [h]
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

lemma logtwo_two : logtwo (2:ℝ) = 1 := by
  rw [logtwo]
  exact div_self (ne_of_gt (Real.log_pos (by norm_num)))

private lemma fin1_eq_zero (i : Fin 1) : i = 0 := by
  have h : i.val < 1 := i.isLt
  have hv : i.val = 0 := by omega
  exact Fin.eq_of_val_eq (by simpa using hv)

private lemma fin2_cases (v : Fin 2) : v = 0 ∨ v = 1 := by
  have h : v.val < 2 := v.isLt
  have hv : v.val = 0 ∨ v.val = 1 := by omega
  rcases hv with h0 | h1
  · exact Or.inl (Fin.eq_of_val_eq (by simpa using h0))
  · exact Or.inr (Fin.eq_of_val_eq (by simpa using h1))

/-- Subsets of `Fin 1` are only `∅` and `univ`. -/
private lemma finset_cases_1 (B : Finset (Fin 1)) : B = ∅ ∨ B = Finset.univ := by
  classical
  by_cases h : B = ∅
  · exact Or.inl h
  · refine Or.inr ?_
    apply Finset.Subset.antisymm
    · exact Finset.subset_univ B
    · intro i _
      have h0 : (0 : Fin 1) ∈ B := by
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h
        rw [fin1_eq_zero a] at ha
        exact ha
      rw [fin1_eq_zero i]
      exact h0

/-- Share distribution for n = 1: share value 0 encodes secret `true`, 1 encodes `false`. -/
private noncomputable def pBit : Bool → ((i : Fin 1) → Fin 2) → ℝ :=
  fun b x => if x 0 = 0 then (if b then 1 else 0) else (if b then 0 else 1)

private lemma pBit_nonneg (b : Bool) (x : Fin 1 → Fin 2) : 0 ≤ pBit b x := by
  rcases fin2_cases (x 0) with h | h
  · have e : pBit b x = (if b then (1:ℝ) else 0) := by simp [pBit, h]
    rw [e]; cases b <;> norm_num
  · have e : pBit b x = (if b then (0:ℝ) else 1) := by simp [pBit, h]
    rw [e]; cases b <;> norm_num

private lemma pBit_sum (b : Bool) : ∑ x : Fin 1 → Fin 2, pBit b x = 1 := by
  have huniv : (Finset.univ : Finset (Fin 1 → Fin 2)) =
      ({(fun _ : Fin 1 => (0:Fin 2)), (fun _ : Fin 1 => (1:Fin 2))} :
        Finset (Fin 1 → Fin 2)) := by
    classical
    apply Finset.ext
    intro f
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases fin2_cases (f 0) with h0 | h1
    · exact Or.inl (funext fun i => by rw [fin1_eq_zero i]; exact h0)
    · exact Or.inr (funext fun i => by rw [fin1_eq_zero i]; exact h1)
  calc ∑ x : Fin 1 → Fin 2, pBit b x
      = ∑ x ∈ ({(fun _ : Fin 1 => (0:Fin 2)), (fun _ : Fin 1 => (1:Fin 2))} :
          Finset (Fin 1 → Fin 2)), pBit b x := by rw [huniv]
    _ = pBit b (fun _ => (0:Fin 2)) + pBit b (fun _ => (1:Fin 2)) := by
        rw [Finset.sum_pair (show (fun _ : Fin 1 => (0:Fin 2)) ≠ (fun _ : Fin 1 => (1:Fin 2)) from by
          intro hh
          have := congrFun hh (0 : Fin 1)
          simp at this)]
    _ = 1 := by
        have e0 : pBit b (fun _ : Fin 1 => (0:Fin 2)) = (if b then (1:ℝ) else 0) := by
          simp [pBit]
        have e1 : pBit b (fun _ : Fin 1 => (1:Fin 2)) = (if b then (0:ℝ) else 1) := by
          simp [pBit]
        rw [e0, e1]
        cases b <;> norm_num

/-- At n = 1, an authorized set must be `univ`. -/
private lemma authorize_n1 (G : Finset (Fin 1) → Prop) (hG : @Access 1 G)
    (A : Finset (Fin 1)) (hGA : G A) : A = Finset.univ := by
  rcases finset_cases_1 A with hA | hA
  · exfalso
    rw [hA] at hGA
    exact hG.1 hGA
  · exact hA

/-- The scheme "share = secret" is perfect for every access structure at n = 1. -/
theorem perfect_scheme_n1 (G : Finset (Fin 1) → Prop) (hG : @Access 1 G) :
    Perfect G (fun _ => 2) := by
  refine ⟨fun _ => by norm_num, pBit, fun b x => pBit_nonneg b x, fun b => pBit_sum b, ?_⟩
  intro A
  constructor
  · intro hGA
    have hAu : A = Finset.univ := authorize_n1 G hG A hGA
    have h0A : (0 : Fin 1) ∈ A := by rw [hAu]; exact Finset.mem_univ 0
    refine ⟨fun v => if v ⟨0, h0A⟩ = (0 : Fin 2) then true else false, ?_⟩
    intro b x hpos
    rcases fin2_cases (x 0) with h0 | h1
    · have e : pBit b x = (if b then (1:ℝ) else 0) := by simp [pBit, h0]
      rw [e] at hpos
      have hb : b = true := by cases b <;> simp_all
      subst hb
      simp [h0]
    · have e : pBit b x = (if b then (0:ℝ) else 1) := by simp [pBit, h1]
      rw [e] at hpos
      have hb : b = false := by cases b <;> simp_all
      subst hb
      simp [h1]
  · intro hng
    have hA0 : A = ∅ := by
      rcases finset_cases_1 A with hA | hA
      · exact hA
      · exfalso
        rw [hA] at hng
        exact hng hG.2.1
    subst hA0
    intro z
    have huniq : ∀ (u v : (i : (∅ : Finset (Fin 1))) → Fin ((fun _ => 2) i)), u = v := by
      intro u v
      apply funext
      intro i'
      exfalso
      exact Finset.notMem_empty i'.val i'.property
    have hsum1 : ∑ x : Fin 1 → Fin 2,
        (if (fun (i : (∅ : Finset (Fin 1))) => x i) = z then pBit true x else 0)
        = ∑ x : Fin 1 → Fin 2, pBit true x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [if_pos (huniq _ z)]
    have hsum2 : ∑ x : Fin 1 → Fin 2,
        (if (fun (i : (∅ : Finset (Fin 1))) => x i) = z then pBit false x else 0)
        = ∑ x : Fin 1 → Fin 2, pBit false x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [if_pos (huniq _ z)]
    rw [hsum1, hsum2, pBit_sum, pBit_sum]

/-- No exponential share bound can hold at n = 1, for ANY positive exponent: at
n = 1 every access structure admits the perfect "share = secret bit" scheme with
logtwo 2 = 1 < 2^c. Hence any proof of an exponential lower bound must start at
some n >= 2. -/
theorem TCS500.Atlas.TCS7526.n1_obstruction :
    ∀ c : ℝ, 0 < c → ¬(∃ G : Finset (Fin 1) → Prop, @Atlas500.B.Access 1 G ∧
      ∀ s, Atlas500.B.Perfect G s → ∃ i, (2:ℝ)^c ≤ Atlas500.B.logtwo (s i)) := by
  intro c hc
  rintro ⟨G, hG, hhard⟩
  obtain ⟨i, hi⟩ := hhard (fun _ => 2) (perfect_scheme_n1 G hG)
  have hnum : (2:ℝ)^c ≤ logtwo (2:ℝ) := by
    have : i = 0 := fin1_eq_zero i
    subst this
    simpa using hi
  rw [logtwo_two] at hnum
  linarith [Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) hc]

/-- The planned child's body is false at n = 1. -/
theorem not_child_body_at_n1 :
    ¬(∃ G, @Access 1 G ∧
      ∀ s, Perfect G s → ∃ i, (2:ℝ)^((1/8:ℝ)*(1:ℕ)) ≤ logtwo (s i)) := by
  rintro ⟨G, hG, hhard⟩
  obtain ⟨i, hi⟩ := hhard (fun _ => 2) (perfect_scheme_n1 G hG)
  have hnum : (2:ℝ)^((1/8:ℝ)*(1:ℕ)) ≤ logtwo (2:ℝ) := by
    have : i = 0 := fin1_eq_zero i
    subst this
    simpa using hi
  rw [logtwo_two] at hnum
  linarith [one_lt_two_rpow_mul_one_eighth]

/-- Hence the planned child theorem `TCS500.Atlas.TCS7526.Core` is false. -/
example : ¬(∀ n ≥ 1, ∃ G, @Atlas500.B.Access n G ∧
    ∀ s, Atlas500.B.Perfect G s → ∃ i, (2:ℝ)^((1/8:ℝ)*n) ≤ Atlas500.B.logtwo (s i)) := by
  intro hcore
  exact not_child_body_at_n1 (hcore 1 (Nat.le_refl 1))

#print axioms not_child_body_at_n1
#print axioms TCS500.Atlas.TCS7526.n1_obstruction

/-- The submitted proof: same type as the target's formal statement
`TCS500.Atlas.TCS7526.n1_obstruction`. -/
theorem solution :
    ∀ c : ℝ, 0 < c → ¬(∃ G : Finset (Fin 1) → Prop, @Atlas500.B.Access 1 G ∧
      ∀ s, Atlas500.B.Perfect G s → ∃ i, (2:ℝ)^c ≤ Atlas500.B.logtwo (s i)) :=
  TCS500.Atlas.TCS7526.n1_obstruction

#print axioms solution