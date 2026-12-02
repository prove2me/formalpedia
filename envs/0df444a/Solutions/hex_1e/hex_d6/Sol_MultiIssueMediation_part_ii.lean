-- Prove2me | solution 1 for MultiIssueMediation.part_ii
-- status  : ACCEPTED   (prove)
-- author  : @furkandotpy
-- created : 2026-12-01T11:10:09.591726+00:00
-- url     : https://prove2.me/submissions/21b0aa0b-0013-44f6-9c86-311e601ad95f

import Mathlib
import Definitions.hex_d7.hex_22.Def_MultiIssueMediation_MediationRule

open MultiIssueMediation

namespace MIMPartII

/-! ### An explicit consistent ordering for every type -/

/-- Category of an issue-`X` alternative for type `t` of negotiator `i`: acceptable `2`, the
outside option `1`, unacceptable `0`. -/
def xcat {m : ℕ} (i : Negotiator) (t : Fin m) : Option (Fin m) → ℕ
  | none => 1
  | some a => match i with
    | .one => if a.val ≤ t.val then 2 else 0
    | .two => if t.val ≤ a.val then 2 else 0

/-- Public score of an alternative for negotiator `i` (larger is better); outside option `0`. -/
def pscore {m : ℕ} (i : Negotiator) : Option (Fin m) → ℕ
  | none => 0
  | some a => match i with
    | .one => m - a.val
    | .two => a.val + 1

/-- Lexicographic comparison `(c, u, v) ≥ (c', u', v')`. -/
def lexGE (c u v c' u' v' : ℕ) : Prop :=
  c' < c ∨ (c' = c ∧ (u' < u ∨ (u' = u ∧ v' ≤ v)))

/-- The standard ordering of type `t` of negotiator `i`: compare the category of `x`, then the
public score of `y`, then the public score of `x`. -/
def stdOrd {m : ℕ} (i : Negotiator) (t : Fin m) (b b' : Bundle m) : Prop :=
  lexGE (xcat i t b.1) (pscore i b.2) (pscore i b.1) (xcat i t b'.1) (pscore i b'.2)
    (pscore i b'.1)

lemma xcat_le_two {m : ℕ} (i : Negotiator) (t : Fin m) (x : Option (Fin m)) :
    xcat i t x ≤ 2 := by
  rcases x with _ | a
  · show 1 ≤ 2
    omega
  · cases i <;> simp only [xcat] <;> split_ifs <;> omega

lemma xcat_some_ne_one {m : ℕ} (i : Negotiator) (t : Fin m) (a : Fin m) :
    xcat i t (some a) ≠ 1 := by
  cases i <;> simp only [xcat] <;> split_ifs <;> omega

/-- The two possible categories of an alternative for negotiator 1, in `omega`-ready form. -/
lemma xcat_one {m : ℕ} (t a : Fin m) :
    (a.val ≤ t.val ∧ xcat .one t (some a) = 2) ∨ (t.val < a.val ∧ xcat .one t (some a) = 0) := by
  by_cases h : a.val ≤ t.val
  · refine Or.inl ⟨h, ?_⟩
    show (if a.val ≤ t.val then 2 else 0) = 2
    rw [if_pos h]
  · refine Or.inr ⟨by omega, ?_⟩
    show (if a.val ≤ t.val then 2 else 0) = 0
    rw [if_neg h]

/-- The two possible categories of an alternative for negotiator 2, in `omega`-ready form. -/
lemma xcat_two {m : ℕ} (t a : Fin m) :
    (t.val ≤ a.val ∧ xcat .two t (some a) = 2) ∨ (a.val < t.val ∧ xcat .two t (some a) = 0) := by
  by_cases h : t.val ≤ a.val
  · refine Or.inl ⟨h, ?_⟩
    show (if t.val ≤ a.val then 2 else 0) = 2
    rw [if_pos h]
  · refine Or.inr ⟨by omega, ?_⟩
    show (if t.val ≤ a.val then 2 else 0) = 0
    rw [if_neg h]

lemma acc_iff {m : ℕ} (i : Negotiator) (t : Fin m) (x : Option (Fin m)) :
    x ∈ acceptable i t ↔ xcat i t x = 2 := by
  rcases x with _ | a
  · exact ⟨fun h => (h : False).elim, fun h => by simp [xcat] at h⟩
  · cases i
    · change a ≤ t ↔ _
      simp only [xcat, Fin.le_def]
      split_ifs with h <;> simp [h]
    · change t ≤ a ↔ _
      simp only [xcat, Fin.le_def]
      split_ifs with h <;> simp [h]

/-- A strict improvement on issue `X` raises the category, or keeps it and raises the score. -/
lemma x_mono {m : ℕ} (i : Negotiator) (t : Fin m) (x x' : Option (Fin m))
    (h : issueXPrefers i t x x') :
    xcat i t x' < xcat i t x ∨ (xcat i t x' = xcat i t x ∧ pscore i x' < pscore i x) := by
  rcases x with _ | a <;> rcases x' with _ | b
  · exact (h : False).elim
  · have hb := b.isLt
    cases i
    · have h' : ¬ b.val ≤ t.val := h
      simp only [xcat, pscore]
      split_ifs
      omega
    · have h' : ¬ t.val ≤ b.val := h
      simp only [xcat, pscore]
      split_ifs
      omega
  · have ha := a.isLt
    cases i
    · have h' : a.val ≤ t.val := h
      simp only [xcat, pscore]
      split_ifs
      omega
    · have h' : t.val ≤ a.val := h
      simp only [xcat, pscore]
      split_ifs
      omega
  · have ha := a.isLt
    have hb := b.isLt
    cases i
    · have h' : a.val < b.val := h
      simp only [xcat, pscore]
      split_ifs <;> omega
    · have h' : b.val < a.val := h
      simp only [xcat, pscore]
      split_ifs <;> omega

/-- A strict improvement on issue `Y` raises the score. -/
lemma y_mono {m : ℕ} (i : Negotiator) (y y' : Option (Fin m)) (h : issueYPrefers i y y') :
    pscore i y' < pscore i y := by
  rcases y with _ | a <;> rcases y' with _ | b
  · exact (h : False).elim
  · exact (h : False).elim
  · have ha := a.isLt
    cases i <;> simp only [pscore] <;> omega
  · have ha := a.isLt
    have hb := b.isLt
    cases i
    · have h' : a.val < b.val := h
      simp only [pscore]
      omega
    · have h' : b.val < a.val := h
      simp only [pscore]
      omega

/-- The deal-breaker comparison is decided by the category alone. -/
lemma xcat_lt_of_db {m : ℕ} (i : Negotiator) (t : Fin m) (x x' : Option (Fin m))
    (hx : x ∈ acceptable i t ∨ x = none) (hx' : x' ∉ acceptable i t) (hne : x ≠ x') :
    xcat i t x' < xcat i t x := by
  have h2 : xcat i t x' ≠ 2 := fun h => hx' ((acc_iff i t x').2 h)
  have hle := xcat_le_two i t x'
  rcases hx with hx | rfl
  · have := (acc_iff i t x).1 hx
    omega
  · rcases x' with _ | b
    · exact absurd rfl hne
    · have h1 := xcat_some_ne_one i t b
      show xcat i t (some b) < 1
      omega

/-- The standard ordering is a consistent ordering (Definition 1). -/
lemma stdOrd_consistent {m : ℕ} (i : Negotiator) (t : Fin m) :
    IsConsistentOrdering i t (stdOrd i t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b b'
    simp only [stdOrd, lexGE]
    omega
  · intro b b' b'' h1 h2
    simp only [stdOrd, lexGE] at h1 h2 ⊢
    omega
  · intro x x' y y' hne hx hy
    have hX := hx.imp (x_mono i t x x') id
    have hY := hy.imp (y_mono i y y') id
    simp only [StrictlyPrefers, stdOrd, lexGE]
    rcases hX with hX | rfl <;> rcases hY with hY | rfl
    · omega
    · omega
    · omega
    · exact absurd rfl hne
  · intro x x' y y' _ _ hx hx' hne
    simp only [stdOrd, lexGE]
    exact Or.inl (xcat_lt_of_db i t x x' hx hx' hne)
  · intro x x' hx hx' hpref
    rcases x with _ | a
    · exact absurd hx (fun h => h)
    rcases x' with _ | b
    · exact absurd hx' (fun h => h)
    have hca := (acc_iff i t (some a)).1 hx
    have hcb := (acc_iff i t (some b)).1 hx'
    have ha := a.isLt
    have hb := b.isLt
    have hlog : ∀ c : Fin m, logroll (some c) = some c.rev := fun _ => rfl
    -- `xcat` and `pscore` stay opaque for `omega`; their values are supplied as equations.
    simp only [stdOrd, lexGE, hlog]
    cases i
    · have h' : a.val < b.val := hpref
      have e1 : pscore Negotiator.one (some a.rev) = m - (m - (a.val + 1)) := by
        simp only [pscore, Fin.val_rev]
      have e2 : pscore Negotiator.one (some b.rev) = m - (m - (b.val + 1)) := by
        simp only [pscore, Fin.val_rev]
      omega
    · have h' : b.val < a.val := hpref
      have e1 : pscore Negotiator.two (some a.rev) = m - (a.val + 1) + 1 := by
        simp only [pscore, Fin.val_rev]
      have e2 : pscore Negotiator.two (some b.rev) = m - (b.val + 1) + 1 := by
        simp only [pscore, Fin.val_rev]
      omega


/-- `stdOrd` between two explicit pairs, unfolded without any simplification. -/
lemma stdOrd_mk {m : ℕ} (i : Negotiator) (t : Fin m) (x y x' y' : Option (Fin m)) :
    stdOrd i t (x, y) (x', y') ↔ (xcat i t x' < xcat i t x ∨ (xcat i t x' = xcat i t x ∧
      (pscore i y' < pscore i y ∨ (pscore i y' = pscore i y ∧ pscore i x' ≤ pscore i x)))) :=
  Iff.rfl

lemma xcat_one_of_le {m : ℕ} {t a : Fin m} (h : a.val ≤ t.val) :
    xcat Negotiator.one t (some a) = 2 := by
  show (if a.val ≤ t.val then 2 else 0) = 2
  rw [if_pos h]

lemma xcat_two_of_le {m : ℕ} {t a : Fin m} (h : t.val ≤ a.val) :
    xcat Negotiator.two t (some a) = 2 := by
  show (if t.val ≤ a.val then 2 else 0) = 2
  rw [if_pos h]

/-! ### Individual rationality and efficiency -/

/-- A bundle that differs from `f_{ℓ,j}` and weakly improves both issues for both negotiators is
strictly preferred by every consistent ordering (monotonicity), contradicting efficiency. -/
lemma improve_contra {m : ℕ} {f : MediationRule m} (hE : Efficient f) {ℓ j : Fin m}
    {x0 y0 : Option (Fin m)} (hf : f ℓ j = (x0, y0)) (x y : Option (Fin m))
    (hne : (x, y) ≠ (x0, y0))
    (hx1 : issueXPrefers Negotiator.one ℓ x x0 ∨ x = x0)
    (hy1 : issueYPrefers Negotiator.one y y0 ∨ y = y0)
    (hx2 : issueXPrefers Negotiator.two j x x0 ∨ x = x0)
    (hy2 : issueYPrefers Negotiator.two y y0 ∨ y = y0) : False := by
  apply hE
  refine ⟨ℓ, j, (x, y), ?_, Negotiator.one, stdOrd Negotiator.one ℓ,
    stdOrd_consistent Negotiator.one ℓ, ?_⟩
  · intro i R hR
    have hR' : IsConsistentOrdering i (typeAt i ℓ j) R := hR
    rw [hf]
    cases i
    · exact (hR'.monotonicity x x0 y y0 hne hx1 hy1).1
    · exact (hR'.monotonicity x x0 y y0 hne hx2 hy2).1
  · rw [hf]
    exact (stdOrd_consistent Negotiator.one ℓ).monotonicity x x0 y y0 hne hx1 hy1


/-- On the diagonal: `f_{k,k} = (x_k, y)` with `y ≠ o_Y` (IR with the standard orderings forces
`x ∈ {o_X, x_k}`; efficiency excludes `o_X` and `o_Y`). -/
lemma diag_shape {m : ℕ} {f : MediationRule m} (hE : Efficient f)
    (hIR : IndividuallyRational f) (k : Fin m) : ∃ c : Fin m, f k k = (some k, some c) := by
  have h1 : stdOrd Negotiator.one k (f k k) (none, none) :=
    hIR Negotiator.one k k (stdOrd Negotiator.one k) (stdOrd_consistent Negotiator.one k)
  have h2 : stdOrd Negotiator.two k (f k k) (none, none) :=
    hIR Negotiator.two k k (stdOrd Negotiator.two k) (stdOrd_consistent Negotiator.two k)
  obtain ⟨x, y, hfk⟩ : ∃ x y : Option (Fin m), f k k = (x, y) := ⟨(f k k).1, (f k k).2, rfl⟩
  rw [hfk, stdOrd_mk] at h1 h2
  rcases x with _ | a
  · exfalso
    exact improve_contra hE hfk (some k) y (by simp) (Or.inl (show k ≤ k from le_refl k))
      (Or.inr rfl) (Or.inl (show k ≤ k from le_refl k)) (Or.inr rfl)
  · have ha : a = k := by
      have n1 : xcat Negotiator.one k (none : Option (Fin m)) = 1 := rfl
      have n2 : xcat Negotiator.two k (none : Option (Fin m)) = 1 := rfl
      have c1 := xcat_one k a
      have c2 := xcat_two k a
      exact Fin.ext (by omega)
    rw [ha] at hfk
    rcases y with _ | c
    · exfalso
      exact improve_contra hE hfk (some k) (some k) (by simp) (Or.inr rfl) (Or.inl trivial)
        (Or.inr rfl) (Or.inl trivial)
    · exact ⟨c, hfk⟩

/-! ### Strategy-proofness at one cell below the diagonal -/

/-- The four strategy-proofness comparisons at a cell `(ℓ, j)` with upper neighbour
`f_{p,j} = (x_α, y_u)` (`p = ℓ - 1`) and right neighbour `f_{ℓ,q} = (x_β, y_v)` (`q = j + 1`),
for the standard orderings, force `f_{ℓ,j}` to be one of the two neighbours. -/
lemma cell_core {m : ℕ} {ℓ j p q α β u v : Fin m} (hp : p.val + 1 = ℓ.val)
    (hq : q.val = j.val + 1) (hαj : j.val ≤ α.val) (hαp : α.val ≤ p.val)
    (hβq : q.val ≤ β.val) (hβl : β.val ≤ ℓ.val) {b : Bundle m}
    (h1 : stdOrd Negotiator.one ℓ b (some α, some u))
    (h2 : stdOrd Negotiator.one p (some α, some u) b)
    (h3 : stdOrd Negotiator.two j b (some β, some v))
    (h4 : stdOrd Negotiator.two q (some β, some v) b) :
    (b = (some α, some u) ∨ b = (some β, some v)) ∧
      (v.val < u.val ∨ (v.val = u.val ∧ β.val ≤ α.val)) := by
  have hu := u.isLt
  have hv := v.isLt
  have ha1 : xcat Negotiator.one ℓ (some α) = 2 := xcat_one_of_le (by omega)
  have ha2 : xcat Negotiator.one p (some α) = 2 := xcat_one_of_le hαp
  have hb3 : xcat Negotiator.two j (some β) = 2 := xcat_two_of_le (by omega)
  have hb4 : xcat Negotiator.two q (some β) = 2 := xcat_two_of_le hβq
  have pu : pscore Negotiator.one (some u) = m - u.val := rfl
  have pα : pscore Negotiator.one (some α) = m - α.val := rfl
  have pv : pscore Negotiator.two (some v) = v.val + 1 := rfl
  have pβ : pscore Negotiator.two (some β) = β.val + 1 := rfl
  obtain ⟨x, y⟩ := b
  rw [stdOrd_mk] at h1 h2 h3 h4
  rcases x with _ | a
  · exfalso
    have n1 : xcat Negotiator.one ℓ (none : Option (Fin m)) = 1 := rfl
    clear h2 h3 h4
    omega
  · have ha := a.isLt
    have pa1 : pscore Negotiator.one (some a) = m - a.val := rfl
    have pa2 : pscore Negotiator.two (some a) = a.val + 1 := rfl
    rcases y with _ | e
    · exfalso
      have n0 : pscore Negotiator.one (none : Option (Fin m)) = 0 := rfl
      have c1 := xcat_one ℓ a
      clear h2 h3 h4
      omega
    · have he := e.isLt
      have pe1 : pscore Negotiator.one (some e) = m - e.val := rfl
      have pe2 : pscore Negotiator.two (some e) = e.val + 1 := rfl
      have hA : a.val ≤ ℓ.val ∧ (e.val < u.val ∨ (e.val = u.val ∧ a.val ≤ α.val)) := by
        have c1 := xcat_one ℓ a
        clear h2 h3 h4
        omega
      have hB : j.val ≤ a.val ∧ (v.val < e.val ∨ (e.val = v.val ∧ β.val ≤ a.val)) := by
        have c3 := xcat_two j a
        clear h1 h2 h4
        omega
      have hC : p.val < a.val ∨ u.val < e.val ∨ (e.val = u.val ∧ α.val ≤ a.val) := by
        have c2 := xcat_one p a
        clear h1 h3 h4
        omega
      have hD : a.val < q.val ∨ e.val < v.val ∨ (e.val = v.val ∧ a.val ≤ β.val) := by
        have c4 := xcat_two q a
        clear h1 h2 h3
        omega
      clear h1 h2 h3 h4
      have key : ((a.val = α.val ∧ e.val = u.val) ∨ (a.val = β.val ∧ e.val = v.val)) ∧
          (v.val < u.val ∨ (v.val = u.val ∧ β.val ≤ α.val)) := by omega
      refine ⟨?_, key.2⟩
      rcases key.1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · left
        rw [Fin.ext k1, Fin.ext k2]
      · right
        rw [Fin.ext k1, Fin.ext k2]

/-- Along the diagonal the `Y`-part strictly decreases: `f_{k,k} = (x_k, y_c)` and
`f_{k+1,k+1} = (x_{k+1}, y_{c₁})` give `c₁ < c` (cell `(k+1, k)`). -/
lemma diag_dec {m : ℕ} {f : MediationRule m} (hSP : StrategyProof f) {k k1 : Fin m}
    (hk : k1.val = k.val + 1) {c c1 : Fin m} (hc : f k k = (some k, some c))
    (hc1 : f k1 k1 = (some k1, some c1)) : c1.val < c.val := by
  have h1 : stdOrd Negotiator.one k1 (f k1 k) (f k k) :=
    hSP.1 k1 k k (stdOrd Negotiator.one k1) (stdOrd_consistent Negotiator.one k1)
  have h2 : stdOrd Negotiator.one k (f k k) (f k1 k) :=
    hSP.1 k k1 k (stdOrd Negotiator.one k) (stdOrd_consistent Negotiator.one k)
  have h3 : stdOrd Negotiator.two k (f k1 k) (f k1 k1) :=
    hSP.2 k1 k k1 (stdOrd Negotiator.two k) (stdOrd_consistent Negotiator.two k)
  have h4 : stdOrd Negotiator.two k1 (f k1 k1) (f k1 k) :=
    hSP.2 k1 k1 k (stdOrd Negotiator.two k1) (stdOrd_consistent Negotiator.two k1)
  rw [hc] at h1 h2
  rw [hc1] at h3 h4
  have key := (cell_core (ℓ := k1) (j := k) (p := k) (q := k1) (α := k) (β := k1)
    (by omega) hk le_rfl le_rfl le_rfl le_rfl h1 h2 h3 h4).2
  omega

/-- A strictly decreasing sequence `g` on `Fin m`: `g k' + d ≤ g k` when `k' = k + d`. -/
lemma dec_chain {m : ℕ} (g : Fin m → ℕ)
    (hdec : ∀ k k1 : Fin m, k1.val = k.val + 1 → g k1 < g k) :
    ∀ d : ℕ, ∀ k k' : Fin m, k'.val = k.val + d → g k' + d ≤ g k := by
  intro d
  induction d with
  | zero =>
    intro k k' h
    have hkk : k' = k := Fin.ext (by omega)
    rw [hkk]
    omega
  | succ d ih =>
    intro k k' h
    have hk' := k'.isLt
    obtain ⟨k'', hk''⟩ : ∃ k'' : Fin m, k''.val = k.val + d := ⟨⟨k.val + d, by omega⟩, rfl⟩
    have h1 := ih k k'' hk''
    have h2 := hdec k'' k' (by omega)
    omega

/-- A strictly decreasing sequence `Fin m → [0, m)` is `k ↦ m - 1 - k`. -/
lemma dec_chain_eq {m : ℕ} (g : Fin m → ℕ) (hbound : ∀ k, g k < m)
    (hdec : ∀ k k1 : Fin m, k1.val = k.val + 1 → g k1 < g k) (k : Fin m) :
    g k = m - 1 - k.val := by
  have hk := k.isLt
  obtain ⟨z, hz⟩ : ∃ z : Fin m, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin m, t.val = m - 1 := ⟨⟨m - 1, by omega⟩, rfl⟩
  have h1 := dec_chain g hdec k.val z k (by omega)
  have h2 := dec_chain g hdec (m - 1 - k.val) k t (by omega)
  have h3 := hbound z
  omega

/-- **Part ii.** `f_{k,k} = b_k` for every `k`. -/
lemma diag_eq {m : ℕ} {f : MediationRule m} (hE : Efficient f) (hIR : IndividuallyRational f)
    (hSP : StrategyProof f) (k : Fin m) : f k k = logrollBundle k := by
  choose D hD using diag_shape hE hIR
  have hdec : ∀ k k1 : Fin m, k1.val = k.val + 1 → (D k1).val < (D k).val :=
    fun k k1 h => diag_dec hSP h (hD k) (hD k1)
  have hval : (D k).val = m - 1 - k.val :=
    dec_chain_eq (fun k => (D k).val) (fun k => (D k).isLt) hdec k
  have hDk : D k = k.rev := Fin.ext (by rw [Fin.val_rev]; omega)
  show f k k = (some k, some k.rev)
  rw [hD k, hDk]

end MIMPartII

open MIMPartII in
theorem solution {m : ℕ} (hm : 2 ≤ m) (f : MediationRule m) (hE : Efficient f)
    (hIR : IndividuallyRational f) (hSP : StrategyProof f) (k : Fin m) :
    f k k = logrollBundle k :=
  diag_eq hE hIR hSP k
