-- Prove2me | solution 1 for BrauerIdem.Splitting.proposition_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:45:35.572579+00:00
-- url     : https://prove2.me/submissions/366293c2-8b3c-429d-b6bf-2a71555aacb2

import Mathlib
import Definitions.hex_95.hex_ab.Def_BrauerIdem_Splitting_Brauer

open BrauerIdem.Splitting

noncomputable section

namespace P2M_04cfa69f

/-! ### The pairing `2j ↔ 2j+1` -/

def pN (k : ℕ) : ℕ := if k % 2 = 0 then k + 1 else k - 1

theorem pN_pN (k : ℕ) : pN (pN k) = k := by unfold pN; split_ifs <;> omega
theorem pN_div (k : ℕ) : pN k / 2 = k / 2 := by unfold pN; split_ifs <;> omega
theorem pN_lt {m k : ℕ} (hm : m % 2 = 0) (hk : k < m) : pN k < m := by
  unfold pN; split_ifs <;> omega

variable {n l : ℕ}

/-! ### The diagram `u` -/

theorem u_inl_ge (i : Fin n) (hi : n - l ≤ i.val) : (uDiag n l).1 (.inl i) = .inr i := by
  show (if (n-l) % 2 = 0 ∧ i.val < n-l then _ else Sum.inr i) = Sum.inr i
  rw [if_neg (by omega)]

theorem u_inr_ge (i : Fin n) (hi : n - l ≤ i.val) : (uDiag n l).1 (.inr i) = .inl i := by
  show (if (n-l) % 2 = 0 ∧ i.val < n-l then _ else Sum.inl i) = Sum.inl i
  rw [if_neg (by omega)]

theorem u_inl_lt (hpar : (n - l) % 2 = 0) (i j : Fin n) (hi : i.val < n - l)
    (hj : j.val = pN i.val) : (uDiag n l).1 (.inl i) = .inl j := by
  show (if (n-l) % 2 = 0 ∧ i.val < n-l then Sum.inl
    (if h : (n - l) % 2 = 0 ∧ i.val < n - l then
      (⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, _⟩ : Fin n) else i) else Sum.inr i) = _
  rw [if_pos ⟨hpar, hi⟩, dif_pos ⟨hpar, hi⟩]
  congr 1; apply Fin.ext; rw [hj]; rfl

theorem u_inr_lt (hpar : (n - l) % 2 = 0) (i j : Fin n) (hi : i.val < n - l)
    (hj : j.val = pN i.val) : (uDiag n l).1 (.inr i) = .inr j := by
  show (if (n-l) % 2 = 0 ∧ i.val < n-l then Sum.inr
    (if h : (n - l) % 2 = 0 ∧ i.val < n - l then
      (⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, _⟩ : Fin n) else i) else Sum.inl i) = _
  rw [if_pos ⟨hpar, hi⟩, dif_pos ⟨hpar, hi⟩]
  congr 1; apply Fin.ext; rw [hj]; rfl

/-! ### Edges of the stacked graph -/

theorem upper_inj : Function.Injective (upper : Node n → Fin 3 × Fin n) := by
  intro a b h
  rcases a with i | i <;> rcases b with j | j <;> simp_all [upper, Prod.ext_iff]

theorem lower_inj : Function.Injective (lower : Node n → Fin 3 × Fin n) := by
  intro a b h
  rcases a with i | i <;> rcases b with j | j <;> simp_all [lower, Prod.ext_iff]

theorem adjU (A B : Diagram n) (a : Node n) :
    (stackGraph A B).Adj (upper a) (upper (A.1 a)) :=
  Or.inl (And.intro (fun h => A.2.2 a (upper_inj h).symm) (Or.inl ⟨a, rfl, rfl⟩))

theorem adjL (A B : Diagram n) (b : Node n) :
    (stackGraph A B).Adj (lower b) (lower (B.1 b)) :=
  Or.inl (And.intro (fun h => B.2.2 b (lower_inj h).symm) (Or.inr ⟨b, rfl, rfl⟩))

theorem reach_inv {T : Type} (A B : Diagram n) (f : Fin 3 × Fin n → T)
    (hU : ∀ a, f (upper a) = f (upper (A.1 a))) (hL : ∀ b, f (lower b) = f (lower (B.1 b)))
    {x y : Fin 3 × Fin n} (h : (stackGraph A B).Reachable x y) : f x = f y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    rw [← ih]
    rcases hadj with ⟨_, ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩⟩ | ⟨_, ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩⟩
    · exact hU a
    · exact hL b
    · exact (hU a).symm
    · exact (hL b).symm

theorem composite_unique {A B C D : Diagram n} (hC : IsComposite A B C)
    (hD : IsComposite A B D) : C = D := by
  apply Subtype.ext; funext x
  have hne : x ≠ C.1 x := fun h => C.2.2 x h.symm
  exact ((hD x (C.1 x) hne).2 ((hC x (C.1 x) hne).1 rfl)).symm

/-! ### Diagrams with the northern arcs `(2j, 2j+1)` -/

def BPC (n l : ℕ) (B : Diagram n) : Prop :=
  ∀ i j : Fin n, i.val < n - l → j.val = pN i.val → B.1 (.inl i) = .inl j

theorem hB_to_PC (hpar : (n - l) % 2 = 0) (B : Diagram n)
    (hB : ∀ i j : Fin n, i.val % 2 = 0 → j.val = i.val + 1 → j.val < n - l →
      B.1 (.inl i) = .inl j) : BPC n l B := by
  intro i j hi hj
  unfold pN at hj
  split_ifs at hj with h2
  · exact hB i j h2 hj (by omega)
  · have h := hB j i (by omega) (by omega) hi
    rw [← h]
    exact B.2.1 _

def BGood (n l : ℕ) (z : Node n) : Prop := ∀ i : Fin n, z = .inl i → n - l ≤ i.val

theorem good_B (hpar : (n - l) % 2 = 0) {B : Diagram n} (hPC : BPC n l B) {z : Node n}
    (hz : BGood n l z) : BGood n l (B.1 z) := by
  intro k hk
  by_contra hlt
  push_neg at hlt
  have hpk : pN k.val < n := by have := pN_lt hpar hlt; omega
  have h1 := hPC k ⟨pN k.val, hpk⟩ hlt rfl
  have h2 : B.1 (B.1 z) = z := B.2.1 z
  rw [← hk, h2] at h1
  have h3 := hz _ h1
  exact absurd h3 (Nat.not_le.mpr (pN_lt hpar hlt))

theorem reach_outer_lower (A : Diagram n) (z : Node n) (hz : BGood n l z) :
    (stackGraph (uDiag n l) A).Reachable (outer z) (lower z) := by
  rcases z with i | k
  · have h := adjU (uDiag n l) A (.inl i)
    rw [u_inl_ge i (hz i rfl)] at h
    exact h.reachable
  · exact SimpleGraph.Reachable.refl _

def bkey (B : Diagram n) (v : Fin 3 × Fin n) : Sym2 (Node n) :=
  if v.1 = 2 then s(.inr v.2, B.1 (.inr v.2)) else s(.inl v.2, B.1 (.inl v.2))

theorem key_outer (B : Diagram n) (x : Node n) : bkey B (outer x) = s(x, B.1 x) := by
  rcases x with i | i <;> simp [bkey, outer]

theorem key_lower (B : Diagram n) (x : Node n) : bkey B (lower x) = s(x, B.1 x) := by
  rcases x with i | i <;> simp [bkey, lower]

theorem key_upper_inl (B : Diagram n) (i : Fin n) :
    bkey B (upper (.inl i)) = s(.inl i, B.1 (.inl i)) := by simp [bkey, upper]

theorem key_upper_inr (B : Diagram n) (i : Fin n) :
    bkey B (upper (.inr i)) = s(.inl i, B.1 (.inl i)) := by simp [bkey, upper]

theorem composite_self (hpar : (n - l) % 2 = 0) (B : Diagram n) (hPC : BPC n l B) :
    IsComposite (uDiag n l) B B := by
  have hU : ∀ a, bkey B (upper a) = bkey B (upper ((uDiag n l).1 a)) := by
    intro a
    rcases a with i | i
    · by_cases hi : i.val < n - l
      · have hj : pN i.val < n := by have := pN_lt hpar hi; omega
        rw [u_inl_lt hpar i ⟨pN i.val, hj⟩ hi rfl, key_upper_inl, key_upper_inl,
          hPC i ⟨pN i.val, hj⟩ hi rfl,
          hPC ⟨pN i.val, hj⟩ i (pN_lt hpar hi) (pN_pN i.val).symm, Sym2.eq_swap]
      · rw [u_inl_ge i (by omega), key_upper_inl, key_upper_inr]
    · by_cases hi : i.val < n - l
      · have hj : pN i.val < n := by have := pN_lt hpar hi; omega
        rw [u_inr_lt hpar i ⟨pN i.val, hj⟩ hi rfl, key_upper_inr, key_upper_inr,
          hPC i ⟨pN i.val, hj⟩ hi rfl,
          hPC ⟨pN i.val, hj⟩ i (pN_lt hpar hi) (pN_pN i.val).symm, Sym2.eq_swap]
      · rw [u_inr_ge i (by omega), key_upper_inl, key_upper_inr]
  have hL : ∀ b, bkey B (lower b) = bkey B (lower (B.1 b)) := by
    intro b
    rw [key_lower, key_lower, B.2.1 b, Sym2.eq_swap]
  intro x y hxy
  constructor
  · intro hxy'
    subst hxy'
    by_cases hx : BGood n l x
    · exact (reach_outer_lower B x hx).trans ((adjL _ B x).reachable.trans
        (reach_outer_lower B (B.1 x) (good_B hpar hPC hx)).symm)
    · unfold BGood at hx
      push_neg at hx
      obtain ⟨i, rfl, hi⟩ := hx
      have hj : pN i.val < n := by have := pN_lt hpar hi; omega
      have h := adjU (uDiag n l) B (.inl i)
      rw [u_inl_lt hpar i ⟨pN i.val, hj⟩ hi rfl] at h
      rw [hPC i ⟨pN i.val, hj⟩ hi rfl]
      exact h.reachable
  · intro hr
    have h := reach_inv (uDiag n l) B (bkey B) hU hL hr
    rw [key_outer, key_outer, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 hxy
    · exact h2

/-! ### Counting loops -/

abbrev LoopC (A B : Diagram n) :=
  {c : (stackGraph A B).ConnectedComponent //
    ∀ v : Fin 3 × Fin n, (stackGraph A B).connectedComponentMk v = c → v.1 = 1}

theorem loops_eq (A B : Diagram n) : loops A B = Nat.card (LoopC A B) :=
  @Fintype.card_eq_nat_card _ _

theorem mid_pair (hpar : (n - l) % 2 = 0) (A : Diagram n) (i i' : Fin n)
    (hi : i.val < n - l) (hi' : i'.val < n - l) (h : i.val / 2 = i'.val / 2) :
    (stackGraph (uDiag n l) A).connectedComponentMk (1, i) =
      (stackGraph (uDiag n l) A).connectedComponentMk (1, i') := by
  by_cases hii : i = i'
  · rw [hii]
  · have hp : i'.val = pN i.val := by
      have : i.val ≠ i'.val := fun h' => hii (Fin.ext h')
      unfold pN; split_ifs <;> omega
    have hadj := adjU (uDiag n l) A (.inr i)
    rw [u_inr_lt hpar i i' hi hp] at hadj
    exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable

theorem mid_top (A : Diagram n) (i : Fin n) (hi : n - l ≤ i.val) :
    (stackGraph (uDiag n l) A).connectedComponentMk (1, i) =
      (stackGraph (uDiag n l) A).connectedComponentMk (0, i) := by
  have hadj := adjU (uDiag n l) A (.inr i)
  rw [u_inr_ge i hi] at hadj
  exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable

theorem loop_lt (A : Diagram n) (c : LoopC (uDiag n l) A) (v : Fin 3 × Fin n)
    (hv : (stackGraph (uDiag n l) A).connectedComponentMk v = c.1) :
    v.1 = 1 ∧ v.2.val < n - l := by
  obtain ⟨a, b⟩ := v
  have ha : a = 1 := c.2 _ hv
  subst ha
  refine ⟨rfl, ?_⟩
  by_contra h
  push_neg at h
  have h0 : (0 : Fin 3) = 1 := c.2 (0, b) (by rw [← mid_top A b h]; exact hv)
  exact absurd h0 (by decide)

def brep {A B : Diagram n} (c : (stackGraph A B).ConnectedComponent) : Fin 3 × Fin n :=
  Quot.out c

theorem brep_spec {A B : Diagram n} (c : (stackGraph A B).ConnectedComponent) :
    (stackGraph A B).connectedComponentMk (brep c) = c := Quot.out_eq c

def bphi (hpar : (n - l) % 2 = 0) (A : Diagram n) (c : LoopC (uDiag n l) A) :
    Fin ((n - l) / 2) :=
  ⟨(brep c.1).2.val / 2, by have := (loop_lt A c (brep c.1) (brep_spec c.1)).2; omega⟩

theorem bphi_inj (hpar : (n - l) % 2 = 0) (A : Diagram n) : Function.Injective (bphi hpar A) := by
  intro c c' h
  have h' : (brep c.1).2.val / 2 = (brep c'.1).2.val / 2 := congrArg Fin.val h
  have h1 := loop_lt A c (brep c.1) (brep_spec c.1)
  have h2 := loop_lt A c' (brep c'.1) (brep_spec c'.1)
  have e1 : brep c.1 = (1, (brep c.1).2) := Prod.ext h1.1 rfl
  have e2 : brep c'.1 = (1, (brep c'.1).2) := Prod.ext h2.1 rfl
  apply Subtype.ext
  calc c.1 = (stackGraph (uDiag n l) A).connectedComponentMk (brep c.1) := (brep_spec c.1).symm
    _ = (stackGraph (uDiag n l) A).connectedComponentMk (1, (brep c.1).2) := congrArg _ e1
    _ = (stackGraph (uDiag n l) A).connectedComponentMk (1, (brep c'.1).2) :=
        mid_pair hpar A _ _ h1.2 h2.2 h'
    _ = (stackGraph (uDiag n l) A).connectedComponentMk (brep c'.1) := (congrArg _ e2).symm
    _ = c'.1 := brep_spec c'.1

theorem loops_le (hpar : (n - l) % 2 = 0) (A : Diagram n) :
    loops (uDiag n l) A ≤ (n - l) / 2 := by
  rw [loops_eq]
  have := Nat.card_le_card_of_injective (bphi hpar A) (bphi_inj hpar A)
  simpa using this

def bg (n l : ℕ) (v : Fin 3 × Fin n) : ℕ :=
  if v.1 = 1 ∧ v.2.val < n - l then v.2.val / 2 else n - l

theorem bg_lower_good {z : Node n} (hz : BGood n l z) : bg n l (lower z) = n - l := by
  rcases z with i | k
  · have := hz i rfl
    unfold bg
    rw [if_neg]
    rintro ⟨_, h⟩
    exact absurd h (Nat.not_lt.mpr this)
  · unfold bg
    rw [if_neg]
    rintro ⟨h, _⟩
    have h' : (2 : Fin 3) = 1 := h
    exact absurd h' (by decide)

theorem bg_inv (hpar : (n - l) % 2 = 0) (B : Diagram n) (hPC : BPC n l B)
    {x y : Fin 3 × Fin n} (h : (stackGraph (uDiag n l) B).Reachable x y) :
    bg n l x = bg n l y := by
  apply reach_inv (uDiag n l) B (bg n l) _ _ h
  · intro a
    rcases a with i | i
    · by_cases hi : i.val < n - l
      · have hj : pN i.val < n := by have := pN_lt hpar hi; omega
        rw [u_inl_lt hpar i ⟨pN i.val, hj⟩ hi rfl]
        simp [bg, upper]
      · rw [u_inl_ge i (by omega)]
        simp [bg, upper, hi]
    · by_cases hi : i.val < n - l
      · have hj : pN i.val < n := by have := pN_lt hpar hi; omega
        rw [u_inr_lt hpar i ⟨pN i.val, hj⟩ hi rfl]
        simp [bg, upper, hi, pN_lt hpar hi, pN_div]
      · rw [u_inr_ge i (by omega)]
        simp [bg, upper, hi]
  · intro b
    by_cases hb : BGood n l b
    · rw [bg_lower_good hb, bg_lower_good (good_B hpar hPC hb)]
    · unfold BGood at hb
      push_neg at hb
      obtain ⟨i, rfl, hi⟩ := hb
      have hj : pN i.val < n := by have := pN_lt hpar hi; omega
      rw [hPC i ⟨pN i.val, hj⟩ hi rfl]
      simp [bg, lower, hi, pN_lt hpar hi, pN_div]

theorem bg_mid (j : ℕ) (hj : 2 * j < n - l) (hj' : 2 * j < n) :
    bg n l ((1 : Fin 3), (⟨2 * j, hj'⟩ : Fin n)) = j := by
  unfold bg
  rw [if_pos ⟨rfl, hj⟩]
  show 2 * j / 2 = j
  omega

theorem loop_of_mid (hpar : (n - l) % 2 = 0) (B : Diagram n) (hPC : BPC n l B) (j : ℕ)
    (hj : j < (n - l) / 2) (hj' : 2 * j < n) :
    ∀ v, (stackGraph (uDiag n l) B).connectedComponentMk v =
      (stackGraph (uDiag n l) B).connectedComponentMk (1, ⟨2 * j, hj'⟩) → v.1 = 1 := by
  intro v hv
  have h := bg_inv hpar B hPC (SimpleGraph.ConnectedComponent.eq.mp hv)
  rw [bg_mid j (by omega) hj'] at h
  unfold bg at h
  split_ifs at h with hc
  · exact hc.1
  · omega

def bpsi (hpar : (n - l) % 2 = 0) (B : Diagram n) (hPC : BPC n l B)
    (j : Fin ((n - l) / 2)) : LoopC (uDiag n l) B :=
  ⟨(stackGraph (uDiag n l) B).connectedComponentMk (1, ⟨2 * j.val, by have := j.isLt; omega⟩),
    loop_of_mid hpar B hPC j.val j.isLt _⟩

theorem bpsi_inj (hpar : (n - l) % 2 = 0) (B : Diagram n) (hPC : BPC n l B) :
    Function.Injective (bpsi hpar B hPC) := by
  intro j j' h
  have h1 := congrArg Subtype.val h
  have h2 := bg_inv hpar B hPC (SimpleGraph.ConnectedComponent.eq.mp h1)
  have hj := j.isLt
  have hj' := j'.isLt
  rw [bg_mid j.val (by omega) _, bg_mid j'.val (by omega) _] at h2
  exact Fin.ext h2

theorem loops_eq_half (hpar : (n - l) % 2 = 0) (B : Diagram n) (hPC : BPC n l B) :
    loops (uDiag n l) B = (n - l) / 2 := by
  apply le_antisymm (loops_le hpar B)
  rw [loops_eq]
  have := Nat.card_le_card_of_injective (bpsi hpar B hPC) (bpsi_inj hpar B hPC)
  simpa using this

/-! ### Maximal number of loops forces the northern arcs -/

theorem arcs_of_max (hpar : (n - l) % 2 = 0) (A : Diagram n)
    (hmax : (n - l) / 2 ≤ loops (uDiag n l) A) :
    ∀ i j : Fin n, i.val % 2 = 0 → j.val = i.val + 1 → j.val < n - l →
      A.1 (.inl i) = .inl j := by
  have hcard : Nat.card (LoopC (uDiag n l) A) = Nat.card (Fin ((n - l) / 2)) := by
    rw [← loops_eq, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact le_antisymm (loops_le hpar A) hmax
  have hsurj := ((Nat.bijective_iff_injective_and_card (bphi hpar A)).mpr
    ⟨bphi_inj hpar A, hcard⟩).2
  have hcomp : ∀ k : Fin n, k.val < n - l → ∃ c : LoopC (uDiag n l) A,
      (stackGraph (uDiag n l) A).connectedComponentMk (1, k) = c.1 ∧
        (bphi hpar A c).val = k.val / 2 := by
    intro k hk
    obtain ⟨c, hc⟩ := hsurj ⟨k.val / 2, by omega⟩
    refine ⟨c, ?_, by rw [hc]⟩
    have h1 := loop_lt A c (brep c.1) (brep_spec c.1)
    have hc' : (brep c.1).2.val / 2 = k.val / 2 := congrArg Fin.val hc
    have e1 : brep c.1 = (1, (brep c.1).2) := Prod.ext h1.1 rfl
    calc (stackGraph (uDiag n l) A).connectedComponentMk (1, k)
        = (stackGraph (uDiag n l) A).connectedComponentMk (1, (brep c.1).2) :=
          mid_pair hpar A k _ hk h1.2 hc'.symm
      _ = (stackGraph (uDiag n l) A).connectedComponentMk (brep c.1) := (congrArg _ e1).symm
      _ = c.1 := brep_spec c.1
  intro i j hi2 hj hjlt
  have hi : i.val < n - l := by omega
  obtain ⟨c, hc1, hc2⟩ := hcomp i hi
  have hz : (stackGraph (uDiag n l) A).connectedComponentMk (lower (A.1 (.inl i))) = c.1 := by
    rw [← hc1]
    exact (SimpleGraph.ConnectedComponent.eq.mpr (adjL (uDiag n l) A (.inl i)).reachable).symm
  have hz1 := loop_lt A c _ hz
  rcases hzv : A.1 (.inl i) with k | k
  · rw [hzv] at hz hz1
    have hk : k.val < n - l := hz1.2
    obtain ⟨c', hc1', hc2'⟩ := hcomp k hk
    have hcc : c = c' := Subtype.ext (hz.symm.trans hc1')
    subst hcc
    have hki : k.val ≠ i.val := by
      intro hki
      have : k = i := Fin.ext hki
      subst this
      exact A.2.2 _ hzv
    have hdiv : k.val / 2 = i.val / 2 := hc2'.symm.trans hc2
    congr 1
    apply Fin.ext
    omega
  · rw [hzv] at hz1
    have h' : (2 : Fin 3) = 1 := hz1.1
    exact absurd h' (by decide)

end P2M_04cfa69f

open P2M_04cfa69f in
theorem solution (n l : ℕ) (hl : l < n) (hpar : Even (n - l)) (B : Diagram n)
    (hB : ∀ i j : Fin n, i.val % 2 = 0 → j.val = i.val + 1 → j.val < n - l →
      B.1 (.inl i) = .inl j) :
    (IsComposite (uDiag n l) B B ∧ loops (uDiag n l) B = (n - l) / 2) ∧
    ∀ A : Diagram n, A ≠ B → IsComposite (uDiag n l) A B →
      loops (uDiag n l) A < (n - l) / 2 := by
  have hpar' : (n - l) % 2 = 0 := Nat.even_iff.mp hpar
  have hPC := hB_to_PC hpar' B hB
  refine ⟨⟨composite_self hpar' B hPC, loops_eq_half hpar' B hPC⟩, ?_⟩
  intro A hAB hcomp
  by_contra hlt
  push_neg at hlt
  have hA := arcs_of_max hpar' A hlt
  have hcompA := composite_self hpar' A (hB_to_PC hpar' A hA)
  exact hAB (composite_unique hcompA hcomp)

end
