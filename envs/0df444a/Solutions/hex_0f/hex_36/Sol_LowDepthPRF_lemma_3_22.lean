-- Prove2me | solution 1 for LowDepthPRF.lemma_3_22
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T06:56:43.45543+00:00
-- url     : https://prove2.me/submissions/35c343be-9a7b-44b2-b47f-dee086eea155

import Mathlib
import Definitions.hex_8d.hex_02.Def_LowDepthPRF_AlmostRandom

open LowDepthPRF

namespace LDPRFSol

/-! ## Toolkit for `uprob` -/

section UprobToolkit

variable {Ω : Type} [Fintype Ω]

open scoped Classical in
lemma uprob_eq_avg (P : Ω → Prop) :
    uprob P = (∑ ω, if P ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  classical
  unfold uprob
  congr 1
  rw [Finset.sum_boole]

lemma uprob_congr {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) : uprob P = uprob Q := by
  have : P = Q := funext fun ω => propext (h ω)
  rw [this]

lemma uprob_false : uprob (fun _ : Ω => False) = 0 := by
  rw [uprob_eq_avg]; simp

lemma uprob_true [Nonempty Ω] : uprob (fun _ : Ω => True) = 1 := by
  rw [uprob_eq_avg]
  have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp [Finset.sum_const, Finset.card_univ]

lemma uprob_nonneg (P : Ω → Prop) : 0 ≤ uprob P := by
  rw [uprob_eq_avg]
  apply div_nonneg
  · exact Finset.sum_nonneg fun ω _ => by split_ifs <;> norm_num
  · exact Nat.cast_nonneg _

lemma uprob_mono {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : uprob P ≤ uprob Q := by
  rw [uprob_eq_avg, uprob_eq_avg]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro ω _
  by_cases hp : P ω
  · simp [hp, h ω hp]
  · simp only [hp, if_false]; split_ifs <;> norm_num

lemma uprob_and_add (P Q : Ω → Prop) :
    uprob (fun ω => P ω ∧ Q ω) + uprob (fun ω => P ω ∧ ¬ Q ω) = uprob P := by
  rw [uprob_eq_avg, uprob_eq_avg, uprob_eq_avg, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hp : P ω <;> by_cases hq : Q ω <;> simp [hp, hq]

lemma uprob_not [Nonempty Ω] (P : Ω → Prop) : uprob (fun ω => ¬ P ω) = 1 - uprob P := by
  have h := uprob_and_add (fun _ : Ω => True) P
  rw [uprob_true] at h
  have e1 : uprob (fun ω => True ∧ P ω) = uprob P := uprob_congr fun ω => by simp
  have e2 : uprob (fun ω => True ∧ ¬ P ω) = uprob (fun ω => ¬ P ω) :=
    uprob_congr fun ω => by simp
  rw [e1, e2] at h
  linarith

/-- Disjoint finite union. -/
lemma uprob_exists {Y : Type} [Fintype Y] (Q : Y → Ω → Prop)
    (hQ : ∀ ω y y', Q y ω → Q y' ω → y = y') :
    uprob (fun ω => ∃ y, Q y ω) = ∑ y, uprob (Q y) := by
  simp only [uprob_eq_avg, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : ∃ y, Q y ω
  · obtain ⟨y0, hy0⟩ := h
    rw [if_pos ⟨y0, hy0⟩]
    rw [Finset.sum_eq_single y0]
    · simp [hy0]
    · intro y _ hne
      have : ¬ Q y ω := fun hy => hne (hQ ω y y0 hy hy0)
      simp [this]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro y _
    have : ¬ Q y ω := fun hy => h ⟨y, hy⟩
    simp [this]

end UprobToolkit

/-! ## The instrumented run of a circuit -/

section Run

variable {a b : ℕ}

/-- The query point of a gate (only oracle gates query). -/
def qpt (g : Instr a b) (w : List Bool) : Option (Fin a → Bool) :=
  match g with
  | .oracle args => some (fun i => w.getD (args i) false)
  | _ => none

/-- Evaluate a gate list on wires `w`, returning the final wires and the query points, in order. -/
def runQ (O : (Fin a → Bool) → (Fin b → Bool)) :
    List (Instr a b) → List Bool → List Bool × List (Fin a → Bool)
  | [], w => (w, [])
  | g :: gs, w =>
      ((runQ O gs (g.step O w)).1, (qpt g w).toList ++ (runQ O gs (g.step O w)).2)

lemma runQ_fst (O : (Fin a → Bool) → (Fin b → Bool)) (gs : List (Instr a b)) (w : List Bool) :
    (runQ O gs w).1 = gs.foldl (Instr.step O) w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => simp [runQ, ih]

lemma runQ_length_le (O : (Fin a → Bool) → (Fin b → Bool)) (gs : List (Instr a b))
    (w : List Bool) : (runQ O gs w).2.length ≤ gs.countP Instr.isOracle := by
  induction gs generalizing w with
  | nil => simp [runQ]
  | cons g gs ih =>
    have := ih (g.step O w)
    cases g <;> simp [runQ, qpt, Instr.isOracle, List.countP_cons] <;> omega

/-- The event "the history `(S, g)` is consistent with `f`, the run ends with output
satisfying `P`, and the final set of query points is good". -/
def EV (good : Finset (Fin a → Bool) → Prop) (S : Finset (Fin a → Bool))
    (g : (Fin a → Bool) → (Fin b → Bool)) (gs : List (Instr a b)) (w : List Bool)
    (P : List Bool → Prop) (f : (Fin a → Bool) → (Fin b → Bool)) : Prop :=
  (∀ s ∈ S, f s = g s) ∧ P (runQ f gs w).1 ∧ good (S ∪ (runQ f gs w).2.toFinset)

lemma runQ_oracle (f : (Fin a → Bool) → (Fin b → Bool)) (args : Fin a → ℕ)
    (gs : List (Instr a b)) (w : List Bool) :
    runQ f (Instr.oracle args :: gs) w =
      ((runQ f gs (w ++ List.ofFn (f (fun i => w.getD (args i) false)))).1,
        (fun i => w.getD (args i) false) ::
          (runQ f gs (w ++ List.ofFn (f (fun i => w.getD (args i) false)))).2) := by
  simp [runQ, qpt, Instr.step]

/-- Oracle gate on a point that is already in the history. -/
lemma ev_oracle_old (good : Finset (Fin a → Bool) → Prop) (S : Finset (Fin a → Bool))
    (g : (Fin a → Bool) → (Fin b → Bool)) (args : Fin a → ℕ) (gs : List (Instr a b))
    (w : List Bool) (P : List Bool → Prop) (hx : (fun i => w.getD (args i) false) ∈ S)
    (f : (Fin a → Bool) → (Fin b → Bool)) :
    EV good S g (Instr.oracle args :: gs) w P f ↔
      EV good S g gs (w ++ List.ofFn (g (fun i => w.getD (args i) false))) P f := by
  set x : Fin a → Bool := fun i => w.getD (args i) false with hxdef
  unfold EV
  rw [runQ_oracle]
  constructor
  · rintro ⟨hc, hP, hg⟩
    have hfx : f x = g x := hc x hx
    rw [hfx] at hP hg
    refine ⟨hc, hP, ?_⟩
    have hU : S ∪ (x :: (runQ f gs (w ++ List.ofFn (g x))).2).toFinset
        = S ∪ (runQ f gs (w ++ List.ofFn (g x))).2.toFinset := by
      ext z
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · subst h; exact Or.inl hx
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    rwa [hU] at hg
  · rintro ⟨hc, hP, hg⟩
    have hfx : f x = g x := hc x hx
    rw [hfx]
    refine ⟨hc, hP, ?_⟩
    have hU : S ∪ (x :: (runQ f gs (w ++ List.ofFn (g x))).2).toFinset
        = S ∪ (runQ f gs (w ++ List.ofFn (g x))).2.toFinset := by
      ext z
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · subst h; exact Or.inl hx
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    rwa [hU]

/-- Oracle gate on a fresh point: split on the answer. -/
lemma ev_oracle_new (good : Finset (Fin a → Bool) → Prop) (S : Finset (Fin a → Bool))
    (g : (Fin a → Bool) → (Fin b → Bool)) (args : Fin a → ℕ) (gs : List (Instr a b))
    (w : List Bool) (P : List Bool → Prop) (hx : (fun i => w.getD (args i) false) ∉ S)
    (f : (Fin a → Bool) → (Fin b → Bool)) :
    EV good S g (Instr.oracle args :: gs) w P f ↔
      ∃ y : Fin b → Bool, EV good (insert (fun i => w.getD (args i) false) S)
        (Function.update g (fun i => w.getD (args i) false) y) gs (w ++ List.ofFn y) P f := by
  set x : Fin a → Bool := fun i => w.getD (args i) false with hxdef
  have hU : ∀ l : List (Fin a → Bool), S ∪ (x :: l).toFinset = insert x S ∪ l.toFinset := by
    intro l
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
    tauto
  unfold EV
  rw [runQ_oracle]
  constructor
  · rintro ⟨hc, hP, hg⟩
    refine ⟨f x, ?_, hP, ?_⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with h | h
      · subst h; simp
      · have hne : s ≠ x := fun e => hx (e ▸ h)
        rw [Function.update_of_ne hne]
        exact hc s h
    · rw [hU] at hg
      exact hg
  · rintro ⟨y, hc, hP, hg⟩
    have hfx : f x = y := by
      have := hc x (Finset.mem_insert_self _ _)
      simpa using this
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      have hne : s ≠ x := fun e => hx (e ▸ hs)
      have := hc s (Finset.mem_insert_of_mem hs)
      rwa [Function.update_of_ne hne] at this
    · rw [hfx]; exact hP
    · rw [hfx, hU]; exact hg

end Run

/-! ## The coupling: two exact oracle systems agree on every good event -/

section Key

variable {a b : ℕ}

/-- `o` is exact on good sets of at most `q` points: on any such set the answers are uniform. -/
def Exact (q : ℕ) (good : Finset (Fin a → Bool) → Prop) {Ω : Type} [Fintype Ω]
    (o : Ω → (Fin a → Bool) → (Fin b → Bool)) : Prop :=
  ∀ (S : Finset (Fin a → Bool)) (g : (Fin a → Bool) → (Fin b → Bool)), S.card ≤ q → good S →
    uprob (fun ω => ∀ s ∈ S, o ω s = g s) = 1 / ((2 : ℝ) ^ b) ^ S.card

lemma ev_new_excl (good : Finset (Fin a → Bool) → Prop) (S : Finset (Fin a → Bool))
    (g : (Fin a → Bool) → (Fin b → Bool)) (x : Fin a → Bool) (gs : List (Instr a b))
    (w : List Bool) (P : List Bool → Prop) (f : (Fin a → Bool) → (Fin b → Bool))
    (y y' : Fin b → Bool)
    (h : EV good (insert x S) (Function.update g x y) gs (w ++ List.ofFn y) P f)
    (h' : EV good (insert x S) (Function.update g x y') gs (w ++ List.ofFn y') P f) : y = y' := by
  have e1 := h.1 x (Finset.mem_insert_self _ _)
  have e2 := h'.1 x (Finset.mem_insert_self _ _)
  simp at e1 e2
  rw [← e1, ← e2]

theorem key (q : ℕ) (good : Finset (Fin a → Bool) → Prop) {Ω₁ Ω₂ : Type} [Fintype Ω₁]
    [Fintype Ω₂] (o₁ : Ω₁ → (Fin a → Bool) → (Fin b → Bool))
    (o₂ : Ω₂ → (Fin a → Bool) → (Fin b → Bool))
    (h₁ : Exact q good o₁) (h₂ : Exact q good o₂) (P : List Bool → Prop) :
    ∀ (gs : List (Instr a b)) (w : List Bool) (S : Finset (Fin a → Bool))
      (g : (Fin a → Bool) → (Fin b → Bool)),
      S.card + gs.countP Instr.isOracle ≤ q →
      uprob (fun ω => EV good S g gs w P (o₁ ω)) = uprob (fun ω => EV good S g gs w P (o₂ ω)) := by
  intro gs
  induction gs with
  | nil =>
    intro w S g hc
    have hS : S.card ≤ q := by simpa using hc
    by_cases hP : P w ∧ good S
    · have e : ∀ f, EV good S g [] w P f ↔ ∀ s ∈ S, f s = g s := by
        intro f; simp [EV, runQ, hP.1, hP.2]
      rw [uprob_congr (fun ω => e (o₁ ω)), uprob_congr (fun ω => e (o₂ ω)),
        h₁ S g hS hP.2, h₂ S g hS hP.2]
    · have e : ∀ f, EV good S g [] w P f ↔ False := by
        intro f
        constructor
        · rintro ⟨_, h1, h2⟩
          simp [runQ] at h1 h2
          exact hP ⟨h1, h2⟩
        · intro h; exact h.elim
      rw [uprob_congr (fun ω => e (o₁ ω)), uprob_congr (fun ω => e (o₂ ω)), uprob_false,
        uprob_false]
  | cons gi gs ih =>
    intro w S g hc
    cases gi with
    | const v =>
      have hc' : S.card + gs.countP Instr.isOracle ≤ q := by
        simpa [List.countP_cons, Instr.isOracle] using hc
      have e : ∀ f, EV good S g (Instr.const v :: gs) w P f ↔
          EV good S g gs (w ++ [v]) P f := fun f => by
        simp [EV, runQ, qpt, Instr.step]
      rw [uprob_congr (fun ω => e (o₁ ω)), uprob_congr (fun ω => e (o₂ ω))]
      exact ih _ S g hc'
    | not i =>
      have hc' : S.card + gs.countP Instr.isOracle ≤ q := by
        simpa [List.countP_cons, Instr.isOracle] using hc
      have e : ∀ f, EV good S g (Instr.not i :: gs) w P f ↔
          EV good S g gs (w ++ [!(w.getD i false)]) P f := fun f => by
        simp [EV, runQ, qpt, Instr.step]
      rw [uprob_congr (fun ω => e (o₁ ω)), uprob_congr (fun ω => e (o₂ ω))]
      exact ih _ S g hc'
    | and i j =>
      have hc' : S.card + gs.countP Instr.isOracle ≤ q := by
        simpa [List.countP_cons, Instr.isOracle] using hc
      have e : ∀ f, EV good S g (Instr.and i j :: gs) w P f ↔
          EV good S g gs (w ++ [w.getD i false && w.getD j false]) P f := fun f => by
        simp [EV, runQ, qpt, Instr.step]
      rw [uprob_congr (fun ω => e (o₁ ω)), uprob_congr (fun ω => e (o₂ ω))]
      exact ih _ S g hc'
    | or i j =>
      have hc' : S.card + gs.countP Instr.isOracle ≤ q := by
        simpa [List.countP_cons, Instr.isOracle] using hc
      have e : ∀ f, EV good S g (Instr.or i j :: gs) w P f ↔
          EV good S g gs (w ++ [w.getD i false || w.getD j false]) P f := fun f => by
        simp [EV, runQ, qpt, Instr.step]
      rw [uprob_congr (fun ω => e (o₁ ω)), uprob_congr (fun ω => e (o₂ ω))]
      exact ih _ S g hc'
    | oracle args =>
      have hc' : S.card + gs.countP Instr.isOracle + 1 ≤ q := by
        simp [List.countP_cons, Instr.isOracle] at hc
        omega
      by_cases hx : (fun i => w.getD (args i) false) ∈ S
      · rw [uprob_congr (fun ω => ev_oracle_old good S g args gs w P hx (o₁ ω)),
          uprob_congr (fun ω => ev_oracle_old good S g args gs w P hx (o₂ ω))]
        exact ih _ S g (by omega)
      · rw [uprob_congr (fun ω => ev_oracle_new good S g args gs w P hx (o₁ ω)),
          uprob_congr (fun ω => ev_oracle_new good S g args gs w P hx (o₂ ω))]
        rw [uprob_exists (fun y ω => EV good (insert (fun i => w.getD (args i) false) S)
              (Function.update g (fun i => w.getD (args i) false) y) gs (w ++ List.ofFn y) P (o₁ ω))
            (fun ω y y' h h' => ev_new_excl good S g _ gs w P _ y y' h h'),
          uprob_exists (fun y ω => EV good (insert (fun i => w.getD (args i) false) S)
              (Function.update g (fun i => w.getD (args i) false) y) gs (w ++ List.ofFn y) P (o₂ ω))
            (fun ω y y' h h' => ev_new_excl good S g _ gs w P _ y y' h h')]
        apply Finset.sum_congr rfl
        intro y _
        exact ih _ _ _ (by rw [Finset.card_insert_of_notMem hx]; omega)

end Key

/-! ## The ideal system is exact -/

section Ideal

variable {Ω : Type} [Fintype Ω]

lemma uprob_eq_card (P : Ω → Prop) [DecidablePred P] :
    uprob P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uprob
  congr!

variable {a b : ℕ}

lemma ideal_exact (q : ℕ) (good : Finset (Fin a → Bool) → Prop) :
    Exact q good (fun f : (Fin a → Bool) → (Fin b → Bool) => f) := by
  classical
  intro S g _ _
  have hY : Fintype.card (Fin b → Bool) = 2 ^ b := by simp
  have hset : (Finset.univ.filter
      (fun f : (Fin a → Bool) → (Fin b → Bool) => ∀ s ∈ S, f s = g s)) =
      Fintype.piFinset (fun x => if x ∈ S then ({g x} : Finset (Fin b → Bool)) else Finset.univ) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h x
      by_cases hx : x ∈ S
      · simp [hx, h x hx]
      · simp [hx]
    · intro h s hs
      have := h s
      simpa [hs] using this
  have hcard : (Finset.univ.filter
      (fun f : (Fin a → Bool) → (Fin b → Bool) => ∀ s ∈ S, f s = g s)).card =
      (2 ^ b) ^ (Fintype.card (Fin a → Bool) - S.card) := by
    rw [hset, Fintype.card_piFinset]
    have : ∀ x : Fin a → Bool, (if x ∈ S then ({g x} : Finset (Fin b → Bool)) else Finset.univ).card
        = if x ∈ S then 1 else 2 ^ b := by
      intro x; by_cases hx : x ∈ S <;> simp [hx, hY]
    simp only [this]
    rw [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul]
    congr 1
    have : (Finset.univ.filter (fun x : Fin a → Bool => x ∉ S)) = Sᶜ := by ext x; simp
    rw [this, Finset.card_compl]
  have htot : Fintype.card ((Fin a → Bool) → (Fin b → Bool)) =
      (2 ^ b) ^ Fintype.card (Fin a → Bool) := by
    rw [Fintype.card_fun, hY]
  have hle : S.card ≤ Fintype.card (Fin a → Bool) := Finset.card_le_univ S
  show uprob (fun ω : (Fin a → Bool) → (Fin b → Bool) => ∀ s ∈ S, ω s = g s) = _
  rw [uprob_eq_card, hcard, htot]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hsplit : (Fintype.card (Fin a → Bool)) = (Fintype.card (Fin a → Bool) - S.card) + S.card :=
    (Nat.sub_add_cancel hle).symm
  push_cast
  rw [hsplit, pow_add]
  simp only [Nat.add_sub_cancel]
  field_simp

end Ideal

/-! ## The real system is exact on good sets, and the per-key comparison -/

section PerKey

variable {a b : ℕ}

lemma real_exact {R AUX : Type} [Fintype R]
    (F : R → AUX → (Fin a → Bool) → (Fin b → Bool)) (q : ℕ)
    (BAD : Set (Set (Fin a → Bool) × AUX))
    (hex : ∀ q' ≤ q, ∀ x : Fin q' → (Fin a → Bool), Function.Injective x →
      ∀ aux : AUX, (Set.range x, aux) ∉ BAD → ∀ y : Fin q' → Fin b → Bool,
        uprob (fun r : R => ∀ i, F r aux (x i) = y i) = 1 / ((2 : ℝ) ^ b) ^ q')
    (aux : AUX) :
    Exact q (fun S => ((S : Set (Fin a → Bool)), aux) ∉ BAD) (fun r : R => F r aux) := by
  intro S g hS hgood
  let x : Fin S.card → (Fin a → Bool) := fun i => ((S.equivFin.symm i : S) : Fin a → Bool)
  have hinj : Function.Injective x :=
    Subtype.val_injective.comp S.equivFin.symm.injective
  have hrange : Set.range x = (S : Set (Fin a → Bool)) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).2
    · intro hz
      exact ⟨S.equivFin ⟨z, hz⟩, by simp [x]⟩
  have h := hex S.card hS x hinj aux (by rw [hrange]; exact hgood) (fun i => g (x i))
  rw [← h]
  apply uprob_congr
  intro r
  constructor
  · intro hr i
    exact hr (x i) (S.equivFin.symm i).2
  · intro hr s hs
    have := hr (S.equivFin ⟨s, hs⟩)
    simpa [x] using this

lemma abs_bound {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (D₁ G₁ : Ω₁ → Prop) (D₂ G₂ : Ω₂ → Prop)
    (hDG : uprob (fun ω => D₁ ω ∧ G₁ ω) = uprob (fun ω => D₂ ω ∧ G₂ ω))
    (hG : uprob G₁ = uprob G₂) :
    |uprob D₁ - uprob D₂| ≤ uprob (fun ω => ¬ G₂ ω) := by
  have a1 := uprob_and_add D₁ G₁
  have a2 := uprob_and_add D₂ G₂
  have n1 := uprob_not G₁
  have n2 := uprob_not G₂
  have m1 : uprob (fun ω => D₁ ω ∧ ¬ G₁ ω) ≤ uprob (fun ω => ¬ G₁ ω) :=
    uprob_mono fun ω h => h.2
  have m2 : uprob (fun ω => D₂ ω ∧ ¬ G₂ ω) ≤ uprob (fun ω => ¬ G₂ ω) :=
    uprob_mono fun ω h => h.2
  have p1 := uprob_nonneg (fun ω => D₁ ω ∧ ¬ G₁ ω)
  have p2 := uprob_nonneg (fun ω => D₂ ω ∧ ¬ G₂ ω)
  rw [abs_le]
  constructor <;> linarith

/-- The query set of the run of a gate list. -/
def Qset (O : (Fin a → Bool) → (Fin b → Bool)) (gs : List (Instr a b)) :
    Finset (Fin a → Bool) := (runQ O gs []).2.toFinset

/-- The output event of a circuit with an empty input. -/
def Dev (A : Circuit a b 0 1) (O : (Fin a → Bool) → (Fin b → Bool)) : Prop :=
  ((runQ O A.gates []).1).getD (A.out 0) false = true

lemma eval_iff (A : Circuit a b 0 1) (O : (Fin a → Bool) → (Fin b → Bool))
    (x0 : Fin 0 → Bool) : A.eval O x0 0 = true ↔ Dev A O := by
  simp [Circuit.eval, Circuit.wires, Dev, runQ_fst, List.ofFn_zero]

lemma Qset_card_le (A : Circuit a b 0 1) (O : (Fin a → Bool) → (Fin b → Bool)) :
    (Qset O A.gates).card ≤ A.queries := by
  unfold Qset Circuit.queries
  exact (List.toFinset_card_le _).trans (runQ_length_le O A.gates [])

/-- For fixed `aux`: the two systems differ by at most the ideal probability of a bad query set. -/
lemma per_key {R : Type} [Fintype R] [Nonempty R]
    (A : Circuit a b 0 1) (q : ℕ) (hq : A.queries ≤ q)
    (good : Finset (Fin a → Bool) → Prop) (o : R → (Fin a → Bool) → (Fin b → Bool))
    (ho : Exact q good o) :
    |uprob (fun r => Dev A (o r)) - uprob (fun f : (Fin a → Bool) → (Fin b → Bool) => Dev A f)|
      ≤ uprob (fun f : (Fin a → Bool) → (Fin b → Bool) => ¬ good (Qset f A.gates)) := by
  have hc : (∅ : Finset (Fin a → Bool)).card + A.gates.countP Instr.isOracle ≤ q := by
    simpa [Circuit.queries] using hq
  have k1 := key q good o (fun f : (Fin a → Bool) → (Fin b → Bool) => f) ho
    (ideal_exact q good) (fun w => w.getD (A.out 0) false = true) A.gates [] ∅
    (fun _ => default) hc
  have k2 := key q good o (fun f : (Fin a → Bool) → (Fin b → Bool) => f) ho
    (ideal_exact q good) (fun _ => True) A.gates [] ∅ (fun _ => default) hc
  have e1 : ∀ f : (Fin a → Bool) → (Fin b → Bool),
      EV good ∅ (fun _ => default) A.gates [] (fun w => w.getD (A.out 0) false = true) f ↔
        Dev A f ∧ good (Qset f A.gates) := fun f => by
    simp [EV, Dev, Qset]
  have e2 : ∀ f : (Fin a → Bool) → (Fin b → Bool),
      EV good ∅ (fun _ => default) A.gates [] (fun _ => True) f ↔ good (Qset f A.gates) :=
    fun f => by simp [EV, Qset]
  simp only [e1, e2] at k1 k2
  exact abs_bound (fun r => Dev A (o r)) (fun r => good (Qset (o r) A.gates))
    (fun f : (Fin a → Bool) → (Fin b → Bool) => Dev A f)
    (fun f : (Fin a → Bool) → (Fin b → Bool) => good (Qset f A.gates)) k1 k2

end PerKey

/-! ## Averaging over the key and assembling the theorem -/

section Final

lemma uprob_prod {R AUX : Type} [Fintype R] [Fintype AUX] (P : R → AUX → Prop) :
    uprob (fun k : R × AUX => P k.1 k.2) =
      (∑ aux, uprob (fun r => P r aux)) / (Fintype.card AUX : ℝ) := by
  classical
  simp only [uprob_eq_avg]
  rw [Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm]

lemma avg_swap {A B : Type} [Fintype A] [Fintype B] (P : A → B → Prop) :
    (∑ x, uprob (fun y => P x y)) / (Fintype.card A : ℝ) =
      (∑ y, uprob (fun x => P x y)) / (Fintype.card B : ℝ) := by
  classical
  simp only [uprob_eq_avg, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

lemma tuple_of_finset {X : Type} (S : Finset X) :
    ∃ x : Fin S.card → X, Function.Injective x ∧ Set.range x = (S : Set X) := by
  refine ⟨fun i => ((S.equivFin.symm i : S) : X),
    Subtype.val_injective.comp S.equivFin.symm.injective, ?_⟩
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact (S.equivFin.symm i).2
  · intro hz
    exact ⟨S.equivFin ⟨z, hz⟩, by simp⟩

end Final

end LDPRFSol

/-! ### Why `LeftMonotone BAD` and `A.WF` are not used

The paper's proof argues along prefixes of the adversary's queries, which is where left-monotonicity of
`BAD` would be needed. The argument here never looks at a prefix: the event `EV` requires the *final*
set of query points to be good, and `Exact` is only applied to that final set (the `nil` case of `key`).
Hence the real and ideal systems assign equal probability to "output bit set and final query set good",
and the remaining probability mass is bounded in the ideal world, for each fixed function, by clause (i)
of `AlmostRandom` applied to that function's (at most `q`) query points. `Instr.step` and `List.getD` are
total, so no well-formedness is needed either. Nothing is weakened and no hypothesis is added. -/

open LDPRFSol in
theorem solution {R AUX : Type} [Fintype R] [Nonempty R] [Fintype AUX] [Nonempty AUX]
    {a b : ℕ} (F : R → AUX → (Fin a → Bool) → (Fin b → Bool)) (q : ℕ) (ε : ℝ)
    (hF : AlmostRandom F q ε) : StrongPRAll (fun k : R × AUX => F k.1 k.2) q ε := by
  obtain ⟨BAD, -, hB⟩ := hF
  have hex : ∀ q' ≤ q, ∀ x : Fin q' → (Fin a → Bool), Function.Injective x →
      ∀ aux : AUX, (Set.range x, aux) ∉ BAD → ∀ y : Fin q' → Fin b → Bool,
        uprob (fun r : R => ∀ i, F r aux (x i) = y i) = 1 / ((2 : ℝ) ^ b) ^ q' :=
    fun q' hq' x hx aux hn y => (hB q' hq' x hx).2 aux hn y
  intro A _ hq
  show |uprob (fun k : R × AUX => A.eval (F k.1 k.2) (fun i => i.elim0) 0 = true) -
      uprob (fun f : (Fin a → Bool) → (Fin b → Bool) => A.eval f (fun i => i.elim0) 0 = true)| < ε
  simp only [eval_iff]
  -- per-key comparison
  have hper : ∀ aux : AUX,
      |uprob (fun r : R => Dev A (F r aux)) -
          uprob (fun f : (Fin a → Bool) → (Fin b → Bool) => Dev A f)| ≤
        uprob (fun f : (Fin a → Bool) → (Fin b → Bool) =>
          ((↑(Qset f A.gates) : Set (Fin a → Bool)), aux) ∈ BAD) := by
    intro aux
    have h := per_key A q hq (fun S => ((S : Set (Fin a → Bool)), aux) ∉ BAD)
      (fun r : R => F r aux) (real_exact F q BAD hex aux)
    refine h.trans (le_of_eq (uprob_congr fun f => ?_))
    exact not_not
  -- the bad probability for a fixed oracle is below ε
  have hβ : ∀ f : (Fin a → Bool) → (Fin b → Bool),
      uprob (fun aux : AUX => ((↑(Qset f A.gates) : Set (Fin a → Bool)), aux) ∈ BAD) < ε := by
    intro f
    obtain ⟨x, hinj, hrange⟩ := tuple_of_finset (Qset f A.gates)
    have hk : (Qset f A.gates).card ≤ q := (Qset_card_le A f).trans hq
    have := (hB _ hk x hinj).1
    rwa [hrange] at this
  have hApos : (0 : ℝ) < Fintype.card AUX := by exact_mod_cast Fintype.card_pos
  have hFpos : (0 : ℝ) < Fintype.card ((Fin a → Bool) → (Fin b → Bool)) := by
    exact_mod_cast Fintype.card_pos
  rw [uprob_prod (fun r aux => Dev A (F r aux))]
  set L := uprob (fun f : (Fin a → Bool) → (Fin b → Bool) => Dev A f) with hL
  have hdiff : (∑ aux, uprob (fun r : R => Dev A (F r aux))) / (Fintype.card AUX : ℝ) - L =
      (∑ aux, (uprob (fun r : R => Dev A (F r aux)) - L)) / (Fintype.card AUX : ℝ) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [hdiff, abs_div, abs_of_pos hApos]
  calc (|∑ aux, (uprob (fun r : R => Dev A (F r aux)) - L)|) / (Fintype.card AUX : ℝ)
      ≤ (∑ aux, |uprob (fun r : R => Dev A (F r aux)) - L|) / (Fintype.card AUX : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hApos.le
    _ ≤ (∑ aux : AUX, uprob (fun f : (Fin a → Bool) → (Fin b → Bool) =>
          ((↑(Qset f A.gates) : Set (Fin a → Bool)), aux) ∈ BAD)) / (Fintype.card AUX : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun aux _ => hper aux) hApos.le
    _ = (∑ f : (Fin a → Bool) → (Fin b → Bool), uprob (fun aux : AUX =>
          ((↑(Qset f A.gates) : Set (Fin a → Bool)), aux) ∈ BAD)) /
          (Fintype.card ((Fin a → Bool) → (Fin b → Bool)) : ℝ) :=
        avg_swap (fun (aux : AUX) (f : (Fin a → Bool) → (Fin b → Bool)) =>
          ((↑(Qset f A.gates) : Set (Fin a → Bool)), aux) ∈ BAD)
    _ < ε := by
        rw [div_lt_iff₀ hFpos]
        calc (∑ f : (Fin a → Bool) → (Fin b → Bool), uprob (fun aux : AUX =>
              ((↑(Qset f A.gates) : Set (Fin a → Bool)), aux) ∈ BAD))
            < ∑ f : (Fin a → Bool) → (Fin b → Bool), ε :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => hβ f
          _ = ε * (Fintype.card ((Fin a → Bool) → (Fin b → Bool)) : ℝ) := by
              simp [Finset.sum_const, Finset.card_univ, mul_comm]
