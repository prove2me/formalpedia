-- Prove2me | solution 1 for LimitsLifting.Approximation.proposition_4_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T00:58:27.755824+00:00
-- url     : https://prove2.me/submissions/08fc10e9-4568-414a-8644-7c0d2939e57c

import Mathlib
import Definitions.hex_4d.hex_a6.Def_MultiplierAssoc206_Resolution_CNF
import Definitions.hex_db.hex_bd.Def_LimitsLifting_Approximation_ApproxModel
import Definitions.hex_f4.hex_95.Def_LimitsLifting_Approximation_CanonicalCover
import Definitions.hex_63.hex_48.Def_LimitsLifting_Approximation_RectangleScheme

open LimitsLifting.Approximation

set_option linter.unusedSectionVars false

namespace LL45

open Classical

/-- Straight-line evaluation: the `k`-th value is computed from the first `k` values. -/
lemma foldl_spec {G V : Type*} (H : List V → G → V) : ∀ l : List G,
    (l.foldl (fun acc g => acc ++ [H acc g]) []).length = l.length ∧
    ∀ k (h1 : k < (l.foldl (fun acc g => acc ++ [H acc g]) []).length) (h2 : k < l.length),
      (l.foldl (fun acc g => acc ++ [H acc g]) [])[k] =
        H ((l.foldl (fun acc g => acc ++ [H acc g]) []).take k) l[k] := by
  intro l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l g ih =>
    obtain ⟨hlen, hk⟩ := ih
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set L := l.foldl (fun acc g => acc ++ [H acc g]) []
    refine ⟨by simp [hlen], ?_⟩
    intro k h1 h2
    simp only [List.length_append, List.length_singleton] at h1 h2
    rcases Nat.lt_or_ge k L.length with hkL | hkL
    · rw [List.getElem_append_left hkL, hk k hkL (by omega),
        List.take_append_of_le_length hkL.le, List.getElem_append_left (by omega)]
    · have hk' : k = L.length := by omega
      subst hk'
      simp [hlen]

/-- An invariant of straight-line evaluation. -/
lemma foldl_inv {G V : Type*} (H : List V → G → V) (P : List V → Prop) (l : List G)
    (step : ∀ acc g, g ∈ l → P acc → P (acc ++ [H acc g])) :
    ∀ acc, P acc → P (l.foldl (fun acc g => acc ++ [H acc g]) acc) := by
  induction l with
  | nil => intro acc h; exact h
  | cons g l ih =>
    intro acc h
    simp only [List.foldl_cons]
    exact ih (fun acc' g' hg' => step acc' g' (List.mem_cons_of_mem _ hg')) _
      (step acc g (List.mem_cons_self) h)

section bp
variable {ι : Type} [Fintype ι] {Z : Set (ι → Bool)} (f : Z → Bool)

lemma card_eq (p : Z → Prop) : Nat.card {z : Z // p z} = Set.ncard {z : Z | p z} :=
  (Nat.card_coe_set_eq {z : Z | p z})

lemma bp_nonneg (E : Z → Prop) : 0 ≤ balancedProb f E := by
  unfold balancedProb
  exact Finset.sum_nonneg fun b _ => by positivity

lemma ratio_le (b : Bool) (E E' : Z → Prop) (h : ∀ z, E z → E' z) :
    Nat.card {z : Z // f z = b ∧ E z} ≤ Nat.card {z : Z // f z = b ∧ E' z} := by
  rw [card_eq, card_eq]
  exact Set.ncard_le_ncard (fun z hz => ⟨hz.1, h z hz.2⟩) (Set.toFinite _)

lemma bp_mono (E E' : Z → Prop) (h : ∀ z, E z → E' z) :
    balancedProb f E ≤ balancedProb f E' := by
  unfold balancedProb
  refine Finset.sum_le_sum fun b _ => ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast ratio_le f b E E' h

lemma bp_le_one (E : Z → Prop) : balancedProb f E ≤ 1 := by
  unfold balancedProb
  have : ∀ b : Bool, (1 / 2 : ℝ) * ((Nat.card {z : Z // f z = b ∧ E z} : ℝ) /
      (Nat.card {z : Z // f z = b} : ℝ)) ≤ 1 / 2 := by
    intro b
    have h1 : Nat.card {z : Z // f z = b ∧ E z} ≤ Nat.card {z : Z // f z = b} := by
      rw [card_eq, card_eq]
      exact Set.ncard_le_ncard (fun z hz => hz.1) (Set.toFinite _)
    have : (Nat.card {z : Z // f z = b ∧ E z} : ℝ) / (Nat.card {z : Z // f z = b} : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast h1) (by positivity)
    linarith
  calc _ ≤ ∑ _b : Bool, (1 / 2 : ℝ) := Finset.sum_le_sum fun b _ => this b
    _ = 1 := by simp

lemma bp_union (E1 E2 : Z → Prop) :
    balancedProb f (fun z => E1 z ∨ E2 z) ≤ balancedProb f E1 + balancedProb f E2 := by
  unfold balancedProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_add, ← add_div]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : Nat.card {z : Z // f z = b ∧ (E1 z ∨ E2 z)} ≤
      Nat.card {z : Z // f z = b ∧ E1 z} + Nat.card {z : Z // f z = b ∧ E2 z} := by
    rw [card_eq, card_eq, card_eq]
    calc Set.ncard {z : Z | f z = b ∧ (E1 z ∨ E2 z)}
        = Set.ncard ({z : Z | f z = b ∧ E1 z} ∪ {z : Z | f z = b ∧ E2 z}) := by
          congr 1; ext z; simp [and_or_left]
      _ ≤ _ := Set.ncard_union_le _ _
  exact_mod_cast this

lemma bp_sum (E : ℕ → Z → Prop) : ∀ s : ℕ,
    balancedProb f (fun z => ∃ j < s, E j z) ≤ ∑ j ∈ Finset.range s, balancedProb f (E j)
  | 0 => by
    simp only [not_lt_zero, false_and, exists_false, Finset.range_zero, Finset.sum_empty]
    have := bp_mono f (fun _ => False) (fun _ => False) (fun _ h => h)
    unfold balancedProb
    simp
  | s + 1 => by
    rw [Finset.sum_range_succ]
    calc balancedProb f (fun z => ∃ j < s + 1, E j z)
        ≤ balancedProb f (fun z => (∃ j < s, E j z) ∨ E s z) := by
          apply bp_mono; intro z ⟨j, hj, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | h'
          · exact Or.inl ⟨j, h', h⟩
          · subst h'; exact Or.inr h
      _ ≤ _ := (bp_union f _ _).trans (by linarith [bp_sum E s])

end bp


section approx
variable {ι : Type} [Fintype ι] {Z : Set (ι → Bool)}

def litM : ι → Bool → (Z → Bool) := fun i b => if b then (fun z => z.1 i) else (fun z => !z.1 i)
def constM : Bool → (Z → Bool) := fun b _ => b
def litP (z : Z) : ι → Bool → Bool := fun i b => if b then z.1 i else !z.1 i

/-- Approximate gate values. -/
def Lapx (A : ApproxModel Z) (C : Circuit ι) : List (Z → Bool) :=
  C.gateValues litM constM A.andOp A.orOp

/-- Exact gate values at a point. -/
def Lpt (C : Circuit ι) (z : Z) : List Bool :=
  C.gateValues (litP z) id (· && ·) (· || ·)

lemma Lapx_spec (A : ApproxModel Z) (C : Circuit ι) :
    (Lapx A C).length = C.gates.length ∧
    ∀ k (h1 : k < (Lapx A C).length) (h2 : k < C.gates.length),
      (Lapx A C)[k] = (if (C.gates[k]).1 then A.andOp else A.orOp)
          ((C.gates[k]).2.1.value litM constM ((Lapx A C).take k))
          ((C.gates[k]).2.2.value litM constM ((Lapx A C).take k)) :=
  foldl_spec (fun acc (g : Bool × Operand ι × Operand ι) =>
    (if g.1 then A.andOp else A.orOp) (g.2.1.value litM constM acc)
      (g.2.2.value litM constM acc)) C.gates

lemma Lpt_spec (C : Circuit ι) (z : Z) :
    (Lpt C z).length = C.gates.length ∧
    ∀ k (h1 : k < (Lpt C z).length) (h2 : k < C.gates.length),
      (Lpt C z)[k] = (if (C.gates[k]).1 then (· && ·) else (· || ·))
          ((C.gates[k]).2.1.value (litP z) id ((Lpt C z).take k))
          ((C.gates[k]).2.2.value (litP z) id ((Lpt C z).take k)) :=
  foldl_spec (fun acc (g : Bool × Operand ι × Operand ι) =>
    (if g.1 then (· && ·) else (· || ·)) (g.2.1.value (litP z) id acc)
      (g.2.2.value (litP z) id acc)) C.gates

lemma opval_mem (A : ApproxModel Z) (acc : List (Z → Bool)) (hacc : ∀ v ∈ acc, v ∈ A.M)
    (o : Operand ι) (hneg : ∀ i, o = .lit i false → (fun z : Z => !z.1 i) ∈ A.M) :
    o.value litM constM acc ∈ A.M := by
  cases o with
  | lit i b =>
    cases b
    · exact hneg i rfl
    · exact A.input_mem i
  | const b =>
    cases b
    · exact A.zero_mem
    · exact A.one_mem
  | gate j =>
    simp only [Operand.value, List.getD_eq_getElem?_getD]
    cases h : acc[j]? with
    | none => exact A.zero_mem
    | some v => exact hacc v (List.mem_of_getElem? h)

def NegOK (A : ApproxModel Z) (C : Circuit ι) : Prop :=
  (∀ g ∈ C.gates, ∀ i, (g.2.1 = .lit i false ∨ g.2.2 = .lit i false) →
    (fun z : Z => !z.1 i) ∈ A.M) ∧
  ∀ i, C.output = .lit i false → (fun z : Z => !z.1 i) ∈ A.M

lemma Lapx_mem (A : ApproxModel Z) (C : Circuit ι) (hneg : NegOK A C) :
    ∀ v ∈ Lapx A C, v ∈ A.M := by
  unfold Lapx Circuit.gateValues
  apply foldl_inv (fun acc (g : Bool × Operand ι × Operand ι) =>
    (if g.1 then A.andOp else A.orOp) (g.2.1.value litM constM acc)
      (g.2.2.value litM constM acc)) (fun acc => ∀ v ∈ acc, v ∈ A.M)
  · intro acc g hg hacc v hv
    rw [List.mem_append] at hv
    rcases hv with hv | hv
    · exact hacc v hv
    · rw [List.mem_singleton] at hv
      subst hv
      have h1 := opval_mem A acc hacc g.2.1 (fun i he => hneg.1 g hg i (Or.inl he))
      have h2 := opval_mem A acc hacc g.2.2 (fun i he => hneg.1 g hg i (Or.inr he))
      cases g.1
      · exact A.or_mem _ h1 _ h2
      · exact A.and_mem _ h1 _ h2
  · intro v hv; simp at hv

lemma take_mem {α : Type*} {L : List α} {k : ℕ} {P : α → Prop} (h : ∀ v ∈ L, P v) :
    ∀ v ∈ L.take k, P v := fun v hv => h v (List.mem_of_mem_take hv)

/-- Operand values agree at `z` when all earlier gate values agree. -/
lemma opval_agree (A : ApproxModel Z) (C : Circuit ι) (z : Z) (o : Operand ι) (k : ℕ)
    (hk : k ≤ C.gates.length)
    (hag : ∀ j (hj : j < k), ((Lapx A C)[j]'(by rw [(Lapx_spec A C).1]; omega)) z =
      (Lpt C z)[j]'(by rw [(Lpt_spec C z).1]; omega)) :
    (o.value litM constM ((Lapx A C).take k)) z = o.value (litP z) id ((Lpt C z).take k) := by
  cases o with
  | lit i b => cases b <;> rfl
  | const b => rfl
  | gate j =>
    simp only [Operand.value, List.getD_eq_getElem?_getD, List.getElem?_take]
    by_cases hj : j < k
    · have hj1 : j < (Lapx A C).length := by rw [(Lapx_spec A C).1]; omega
      have hj2 : j < (Lpt C z).length := by rw [(Lpt_spec C z).1]; omega
      simp only [if_pos hj, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2,
        Option.getD_some]
      exact hag j hj
    · simp only [if_neg hj, Option.getD_none]
      rfl

/-- The local error event of gate `k`. -/
def Loc (A : ApproxModel Z) (C : Circuit ι) (k : ℕ) (z : Z) : Prop :=
  if h : k < C.gates.length then
    (if (C.gates[k]).1 then A.andOp else A.orOp)
        ((C.gates[k]).2.1.value litM constM ((Lapx A C).take k))
        ((C.gates[k]).2.2.value litM constM ((Lapx A C).take k)) z ≠
      (if (C.gates[k]).1 then (· && ·) else (· || ·))
        ((C.gates[k]).2.1.value litM constM ((Lapx A C).take k) z)
        ((C.gates[k]).2.2.value litM constM ((Lapx A C).take k) z)
  else False

lemma err_loc (A : ApproxModel Z) (C : Circuit ι) (z : Z) : ∀ k (hk : k < C.gates.length),
    ((Lapx A C)[k]'(by rw [(Lapx_spec A C).1]; omega)) z ≠
      (Lpt C z)[k]'(by rw [(Lpt_spec C z).1]; omega) → ∃ j ≤ k, Loc A C j z := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hne
    by_contra hno
    push Not at hno
    have hag : ∀ j (hj : j < k), ((Lapx A C)[j]'(by rw [(Lapx_spec A C).1]; omega)) z =
        (Lpt C z)[j]'(by rw [(Lpt_spec C z).1]; omega) := by
      intro j hj
      by_contra h
      obtain ⟨j', hj', hl⟩ := ih j hj (by omega) h
      exact hno j' (by omega) hl
    apply hne
    rw [(Lapx_spec A C).2 k _ hk, (Lpt_spec C z).2 k _ hk]
    have hloc := hno k le_rfl
    unfold Loc at hloc
    rw [dif_pos hk, not_not] at hloc
    rw [hloc, opval_agree A C z _ k hk.le hag, opval_agree A C z _ k hk.le hag]


lemma loc_le_delta (f : Z → Bool) (A : ApproxModel Z) (C : Circuit ι) (hneg : NegOK A C)
    (j : ℕ) : balancedProb f (Loc A C j) ≤ deltaM f A.M A.andOp A.orOp := by
  have hbdd : BddAbove {r : ℝ | ∃ g ∈ A.M, ∃ h ∈ A.M,
      r = balancedProb f (fun z => A.andOp g h z ≠ (g z && h z)) ∨
      r = balancedProb f (fun z => A.orOp g h z ≠ (g z || h z))} := by
    refine ⟨1, ?_⟩
    rintro r ⟨g, -, h, -, rfl | rfl⟩ <;> exact bp_le_one f _
  unfold Loc
  by_cases hj : j < C.gates.length
  · simp only [dif_pos hj]
    have hmem : ∀ v ∈ (Lapx A C).take j, v ∈ A.M := take_mem (Lapx_mem A C hneg)
    set g := C.gates[j]
    have hg : g ∈ C.gates := List.getElem_mem _
    have h1 := opval_mem A _ hmem g.2.1 (fun i he => hneg.1 g hg i (Or.inl he))
    have h2 := opval_mem A _ hmem g.2.2 (fun i he => hneg.1 g hg i (Or.inr he))
    apply le_csSup hbdd
    cases g.1
    · exact ⟨_, h1, _, h2, Or.inr rfl⟩
    · exact ⟨_, h1, _, h2, Or.inl rfl⟩
  · simp only [dif_neg hj]
    have h0 : balancedProb f (fun _ => False) ≤
        balancedProb f (fun z => A.andOp (fun _ => false) (fun _ => false) z ≠
          ((fun _ : Z => false) z && (fun _ : Z => false) z)) :=
      bp_mono f _ _ (fun _ h => h.elim)
    exact h0.trans (le_csSup hbdd ⟨_, A.zero_mem, _, A.zero_mem, Or.inl rfl⟩)

lemma approx_bound (f : Z → Bool) (A : ApproxModel Z) (C : Circuit ι) (hC : Computes C f)
    (hneg : NegOK A C) : A.mu f ≤ (C.size : ℝ) := by
  set δ := deltaM f A.M A.andOp A.orOp with hδ
  set gout := C.output.value litM constM (Lapx A C) with hgout
  have hgmem : gout ∈ A.M := opval_mem A _ (Lapx_mem A C hneg) _ hneg.2
  -- the output error is contained in the union of the local errors
  have hcont : ∀ z, f z ≠ gout z → ∃ j < C.gates.length, Loc A C j z := by
    intro z hz
    by_contra hno
    push Not at hno
    apply hz
    have hag : ∀ j (hj : j < C.gates.length),
        ((Lapx A C)[j]'(by rw [(Lapx_spec A C).1]; omega)) z =
          (Lpt C z)[j]'(by rw [(Lpt_spec C z).1]; omega) := by
      intro j hj
      by_contra h
      obtain ⟨j', hj', hl⟩ := err_loc A C z j hj h
      exact hno j' (by omega) hl
    have := opval_agree A C z C.output C.gates.length le_rfl hag
    rw [List.take_of_length_le (by rw [(Lapx_spec A C).1]),
      List.take_of_length_le (by rw [(Lpt_spec C z).1])] at this
    rw [← hC z, hgout, this]
    rfl
  have heps : epsM f A.M ≤ balancedProb f (fun z => f z ≠ gout z) := by
    apply csInf_le
    · exact ⟨0, by rintro r ⟨g, -, rfl⟩; exact bp_nonneg f _⟩
    · exact ⟨gout, hgmem, rfl⟩
  have hsum : balancedProb f (fun z => f z ≠ gout z) ≤ C.gates.length * δ := by
    calc _ ≤ balancedProb f (fun z => ∃ j < C.gates.length, Loc A C j z) := bp_mono f _ _ hcont
      _ ≤ ∑ j ∈ Finset.range C.gates.length, balancedProb f (Loc A C j) := bp_sum f _ _
      _ ≤ ∑ _j ∈ Finset.range C.gates.length, δ :=
          Finset.sum_le_sum fun j _ => loc_le_delta f A C hneg j
      _ = C.gates.length * δ := by simp
  have heps0 : 0 ≤ epsM f A.M := by
    apply Real.sInf_nonneg
    rintro r ⟨g, -, rfl⟩; exact bp_nonneg f _
  unfold ApproxModel.mu muM
  rw [← hδ]
  rcases le_or_gt δ 0 with h | h
  · exact (div_nonpos_of_nonneg_of_nonpos heps0 h).trans (by positivity)
  · rw [div_le_iff₀ h]
    unfold Circuit.size
    linarith

end approx


section dnf
variable {ι : Type} [Fintype ι] {Z : Set (ι → Bool)}

/-- The literal operand of position `(t, u)` of the DNF circuit. -/
def litOp (P : List Z) (I : List ι) (t u : ℕ) : Operand ι :=
  if h : t < P.length ∧ u < I.length then
    (if (P[t]'h.1).1 (I[u]'h.2) then .lit (I[u]'h.2) true else .const true)
  else .const true

def termOp (d t : ℕ) : Operand ι := if d = 0 then .const true else .gate (t * d + d - 1)

def gateAt (P : List Z) (I : List ι) (k : ℕ) : Bool × Operand ι × Operand ι :=
  if k < P.length * I.length then
    (true, (if k % I.length = 0 then .const true else .gate (k - 1)),
      litOp P I (k / I.length) (k % I.length))
  else
    (false, (if k - P.length * I.length = 0 then .const false else .gate (k - 1)),
      termOp I.length (k - P.length * I.length))

def dnf (P : List Z) (I : List ι) : Circuit ι where
  gates := List.ofFn (fun k : Fin (P.length * I.length + P.length) => gateAt P I k.1)
  output := if P.length = 0 then .const false
    else .gate (P.length * I.length + P.length - 1)

lemma dnf_len (P : List Z) (I : List ι) :
    (dnf P I).gates.length = P.length * I.length + P.length := by simp [dnf]

lemma dnf_get (P : List Z) (I : List ι) (k : ℕ) (hk : k < (dnf P I).gates.length) :
    (dnf P I).gates[k] = gateAt P I k := by simp [dnf]

lemma dnf_wf (P : List Z) (I : List ι) : (dnf P I).WellFormed := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [dnf_get]
    rw [dnf_len] at hk
    unfold gateAt
    split_ifs with h1 h2 h3 h3
    all_goals (try simp only [litOp, termOp]; try split_ifs)
    all_goals (simp [Operand.RefsBelow]; try omega)
    all_goals first
      | (apply Nat.pos_of_ne_zero; rintro rfl; simp at *)
      | (have ht : k - P.length * I.length + 1 ≤ P.length := by omega
         have hm := Nat.mul_le_mul_right I.length ht
         rw [Nat.add_mul, one_mul] at hm
         have hd : 0 < I.length := by omega
         generalize (k - P.length * I.length) * I.length = a at hm ⊢
         generalize P.length * I.length = b at hm h1 h3 hk ⊢
         omega)
      | trace_state
  · simp only [dnf, List.length_ofFn]
    split_ifs with h
    · trivial
    · simp only [Operand.RefsBelow]; omega


lemma dnf_mono (P : List Z) (I : List ι) : (dnf P I).IsMonotone := by
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    rw [dnf_get]
    unfold gateAt
    constructor <;> intro i <;> split_ifs <;> simp [litOp, termOp] <;> split_ifs <;> simp
  · intro i; simp only [dnf]; split_ifs <;> simp

def litB (P : List Z) (I : List ι) (z : Z) (t u : ℕ) : Bool :=
  (litOp P I t u).value (litP z) id []

lemma litB_true (P : List Z) (I : List ι) (z : Z) (t u : ℕ) (ht : t < P.length)
    (hu : u < I.length) : litB P I z t u = true ↔ ((P[t]).1 (I[u]) = true → z.1 (I[u]) = true) := by
  unfold litB litOp
  rw [dif_pos ⟨ht, hu⟩]
  split_ifs with h
  · simp [Operand.value, litP, h]
  · simp [Operand.value, h]

lemma valP_gate (C : Circuit ι) (z : Z) (k j : ℕ) (hj : j < k) (hk : k ≤ C.gates.length) :
    (Operand.gate j).value (litP z) id ((Lpt C z).take k) =
      (Lpt C z)[j]'(by rw [(Lpt_spec C z).1]; omega) := by
  have hj2 : j < (Lpt C z).length := by rw [(Lpt_spec C z).1]; omega
  simp only [Operand.value, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj,
    List.getElem?_eq_getElem hj2, Option.getD_some]

lemma valP_lit_indep (z : Z) (L L' : List Bool) (P : List Z) (I : List ι) (t u : ℕ) :
    (litOp P I t u).value (litP z) id L = (litOp P I t u).value (litP z) id L' := by
  unfold litOp; split_ifs <;> rfl

lemma claimA (P : List Z) (I : List ι) (z : Z) (t : ℕ) (ht : t < P.length) :
    ∀ u (hu : u < I.length),
      (Lpt (dnf P I) z)[t * I.length + u]'(by
        rw [(Lpt_spec _ z).1, dnf_len]
        have := Nat.mul_le_mul_right I.length (show t + 1 ≤ P.length by omega)
        rw [Nat.add_mul, one_mul] at this; omega) =
        (List.range (u + 1)).all (fun u' => litB P I z t u') := by
  intro u
  have hd : ∀ u, u < I.length → t * I.length + u < P.length * I.length := by
    intro u hu
    have := Nat.mul_le_mul_right I.length (show t + 1 ≤ P.length by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hdpos : ∀ u, u < I.length → 0 < I.length := fun u hu => by omega
  induction u with
  | zero =>
    intro hu
    have hk := hd 0 hu
    have hk' : t * I.length + 0 < (dnf P I).gates.length := by rw [dnf_len]; omega
    rw [(Lpt_spec _ z).2 _ _ hk', dnf_get _ _ _ hk']
    have hmod : (t * I.length + 0) % I.length = 0 := by simp
    have hdiv : (t * I.length + 0) / I.length = t := by
      simp [Nat.mul_div_cancel _ (hdpos 0 hu)]
    simp only [gateAt, if_pos hk, if_pos hmod, hdiv, if_true, List.range_one, List.all_cons,
      List.all_nil, Bool.and_true]
    rw [hmod]
    unfold litB
    rw [valP_lit_indep z _ []]
    simp [Operand.value]
  | succ u ih =>
    intro hu
    have hk := hd (u + 1) hu
    have hk' : t * I.length + (u + 1) < (dnf P I).gates.length := by rw [dnf_len]; omega
    rw [(Lpt_spec _ z).2 _ _ hk', dnf_get _ _ _ hk']
    have hd0 := hdpos _ hu
    have hmod : (t * I.length + (u + 1)) % I.length = u + 1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
    have hdiv : (t * I.length + (u + 1)) / I.length = t := by
      rw [Nat.mul_comm, Nat.mul_add_div hd0, Nat.div_eq_of_lt hu, add_zero]
    have hne : ¬ (u + 1 = 0) := by omega
    simp only [gateAt, if_pos hk, hmod, hdiv, if_neg hne, if_true]
    rw [valP_gate _ z _ _ (by omega) hk'.le]
    have := ih (by omega)
    have e : ∀ (a b : ℕ) (h : a = b) (ha : a < (Lpt (dnf P I) z).length)
      (hb : b < (Lpt (dnf P I) z).length), (Lpt (dnf P I) z)[a] = (Lpt (dnf P I) z)[b] := by
      intro a b h _ _; subst h; rfl
    rw [e _ (t * I.length + u) (by omega) _ (by rw [(Lpt_spec _ z).1, dnf_len]; omega), this,
      List.range_succ, List.all_append]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    unfold litB
    rw [valP_lit_indep z (List.take (t * I.length + (u + 1)) (Lpt (dnf P I) z)) []]
    simp only [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

def tB (P : List Z) (I : List ι) (z : Z) (t : ℕ) : Bool :=
  (List.range I.length).all (fun u => litB P I z t u)

lemma termB (P : List Z) (I : List ι) (z : Z) (t : ℕ) (ht : t < P.length) (k : ℕ)
    (hk1 : P.length * I.length ≤ k) (hk2 : k ≤ (dnf P I).gates.length) :
    (termOp I.length t : Operand ι).value (litP z) id ((Lpt (dnf P I) z).take k) = tB P I z t := by
  unfold termOp tB
  split_ifs with hd
  · simp [Operand.value, hd]
  · have hle : t * I.length + I.length ≤ P.length * I.length := by
      have := Nat.mul_le_mul_right I.length (show t + 1 ≤ P.length by omega)
      rw [Nat.add_mul, one_mul] at this; exact this
    rw [valP_gate _ z k _ (by omega) hk2]
    have hA := claimA P I z t ht (I.length - 1) (by omega)
    have e : ∀ (a b : ℕ) (h : a = b) (ha : a < (Lpt (dnf P I) z).length)
      (hb : b < (Lpt (dnf P I) z).length), (Lpt (dnf P I) z)[a] = (Lpt (dnf P I) z)[b] := by
      intro a b h _ _; subst h; rfl
    rw [e _ (t * I.length + (I.length - 1)) (by omega) _
      (by rw [(Lpt_spec _ z).1, dnf_len]; omega), hA, Nat.sub_add_cancel (by omega)]

lemma claimB (P : List Z) (I : List ι) (z : Z) :
    ∀ t (ht : t < P.length),
      (Lpt (dnf P I) z)[P.length * I.length + t]'(by rw [(Lpt_spec _ z).1, dnf_len]; omega) =
        (List.range (t + 1)).any (fun t' => tB P I z t') := by
  intro t
  induction t with
  | zero =>
    intro ht
    have hk' : P.length * I.length + 0 < (dnf P I).gates.length := by rw [dnf_len]; omega
    rw [(Lpt_spec _ z).2 _ _ hk', dnf_get _ _ _ hk']
    have hn : ¬ (P.length * I.length + 0 < P.length * I.length) := by omega
    simp only [gateAt, if_neg hn, Nat.add_sub_cancel_left, if_true, Bool.false_eq_true,
      if_false]
    rw [termB P I z 0 ht _ (by omega) hk'.le]
    simp [Operand.value]
  | succ t ih =>
    intro ht
    have hk' : P.length * I.length + (t + 1) < (dnf P I).gates.length := by rw [dnf_len]; omega
    rw [(Lpt_spec _ z).2 _ _ hk', dnf_get _ _ _ hk']
    have hn : ¬ (P.length * I.length + (t + 1) < P.length * I.length) := by omega
    have hne : ¬ (t + 1 = 0) := by omega
    simp only [gateAt, if_neg hn, Nat.add_sub_cancel_left, if_neg hne, Bool.false_eq_true,
      if_false]
    rw [termB P I z (t + 1) ht _ (by omega) hk'.le, valP_gate _ z _ _ (by omega) hk'.le]
    have := ih (by omega)
    have e : ∀ (a b : ℕ) (h : a = b) (ha : a < (Lpt (dnf P I) z).length)
      (hb : b < (Lpt (dnf P I) z).length), (Lpt (dnf P I) z)[a] = (Lpt (dnf P I) z)[b] := by
      intro a b h _ _; subst h; rfl
    rw [e _ (P.length * I.length + t) (by omega) _
      (by rw [(Lpt_spec _ z).1, dnf_len]; omega), this]
    simp only [List.range_succ (n := t + 1), List.any_append, List.any_cons, List.any_nil,
      Bool.or_false]

lemma dnf_eval (P : List Z) (I : List ι) (z : Z) :
    (dnf P I).eval z.1 = (List.range P.length).any (fun t => tB P I z t) := by
  have h : (dnf P I).eval z.1 = (dnf P I).output.value (litP z) id (Lpt (dnf P I) z) := rfl
  rw [h]
  by_cases hr : P.length = 0
  · simp [dnf, hr, Operand.value]
  · have hout : (dnf P I).output = .gate (P.length * I.length + (P.length - 1)) := by
      simp only [dnf, if_neg hr]; congr 1; omega
    rw [hout]
    have hlt : P.length * I.length + (P.length - 1) < (Lpt (dnf P I) z).length := by
      rw [(Lpt_spec _ z).1, dnf_len]; omega
    simp only [Operand.value, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
    rw [claimB P I z (P.length - 1) (by omega), Nat.sub_add_cancel (by omega)]

lemma tB_iff (P : List Z) (z : Z) (t : ℕ) (ht : t < P.length) :
    tB P (Finset.univ : Finset ι).toList z t = true ↔ ∀ i, (P[t]).1 i = true → z.1 i = true := by
  unfold tB
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    obtain ⟨u, hu, hui⟩ := List.mem_iff_getElem.mp
      (Finset.mem_toList.mpr (Finset.mem_univ i))
    have := (litB_true P _ z t u ht hu).mp (h u (List.mem_range.mpr hu))
    rw [hui] at this; exact this hi
  · intro h u hu
    have hu' := List.mem_range.mp hu
    exact (litB_true P _ z t u ht hu').mpr (h _)

lemma dnf_computes (f : Z → Bool) (hf : PartialMonotone f) :
    ∃ C : Circuit ι, C.WellFormed ∧ C.IsMonotone ∧ Computes C f := by
  let P : List Z := (Finset.univ.filter (fun z : Z => f z = true)).toList
  refine ⟨dnf P (Finset.univ : Finset ι).toList, dnf_wf _ _, dnf_mono _ _, fun z => ?_⟩
  rw [dnf_eval]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, htB⟩
    have ht' := List.mem_range.mp ht
    have hle := (tB_iff P z t ht').mp htB
    have hmem : P[t] ∈ P := List.getElem_mem ht'
    have hft : f P[t] = true := (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
    have := hf P[t] z (fun i => by
      cases h : (P[t]).1 i
      · exact Bool.false_le _
      · rw [hle i h])
    rw [hft] at this
    exact Bool.eq_true_of_true_le this
  · intro hz
    have hmem : z ∈ P := by simp [P, hz]
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨t, List.mem_range.mpr ht, (tB_iff P _ t ht).mpr (fun i h => h)⟩

end dnf

theorem main {ι : Type} [Fintype ι] {Z : Set (ι → Bool)}
    (f : Z → Bool) (hf : PartialMonotone f) (A : ApproxModel Z) :
    A.mu f ≤ monotoneSize f ∧ (A.IsNonMonotone → A.mu f ≤ circuitSize f) := by
  obtain ⟨C0, hwf, hmon, hcomp⟩ := dnf_computes f hf
  constructor
  · have hne : (monotoneSize f) ∈
        {s : ℕ | ∃ C : Circuit ι, C.WellFormed ∧ C.IsMonotone ∧ Computes C f ∧ C.size = s} :=
      Nat.sInf_mem ⟨_, C0, hwf, hmon, hcomp, rfl⟩
    obtain ⟨C, -, hCm, hC, hs⟩ := hne
    rw [← hs]
    refine approx_bound f A C hC ⟨fun g hg i h => ?_, fun i h => ?_⟩
    · exfalso
      rcases h with h | h
      · exact (hCm.1 g hg).1 i h
      · exact (hCm.1 g hg).2 i h
    · exact absurd h (hCm.2 i)
  · intro hA
    have hne : (circuitSize f) ∈
        {s : ℕ | ∃ C : Circuit ι, C.WellFormed ∧ Computes C f ∧ C.size = s} :=
      Nat.sInf_mem ⟨_, C0, hwf, hcomp, rfl⟩
    obtain ⟨C, -, hC, hs⟩ := hne
    rw [← hs]
    exact approx_bound f A C hC ⟨fun g _ i _ => hA i, fun i _ => hA i⟩

end LL45


open MultiplierAssoc206.Resolution
open LimitsLifting.Approximation

theorem solution {ι : Type} [Fintype ι] {Z : Set (ι → Bool)} (f : Z → Bool)
    (hf : PartialMonotone f) (A : ApproxModel Z) :
    A.mu f ≤ (monotoneSize f : ℝ) ∧ (A.IsNonMonotone → A.mu f ≤ (circuitSize f : ℝ)) :=
  LL45.main f hf A
