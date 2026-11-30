-- Prove2me | solution 1 for ArbSlowFP.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-28T17:41:13.750116+00:00
-- url     : https://prove2.me/submissions/6487a791-6068-4bd6-ad37-bf3cd7d0c4eb

import Mathlib
import Definitions.hex_0a.hex_bc.Def_ArbSlowFP_IsFPRun

open Matrix

open ArbSlowFP

namespace P2MHole01_1b3c490a
universe u_1
-- `range f` bounded above: `⨆ (c • f) ≤ c • ⨆ f`.
theorem sup_smul_le {ι : Type u_1} (c : ℝ) (f : ι → ℝ) (hc : (0 : ℝ) < c)
    (hB : BddAbove (Set.range f)) :
    (⨆ (i : ι), (c • f) i) ≤ c • ⨆ (i : ι), f i := by
  by_cases hne : (Set.range (c • f)).Nonempty
  · exact csSup_le hne fun y hy => by
      obtain ⟨i, rfl⟩ := hy
      simpa using mul_le_mul_of_nonneg_left (le_ciSup hB i) hc.le
  · haveI : IsEmpty ι := ⟨fun i => hne ⟨(c • f) i, Set.mem_range.2 ⟨i, rfl⟩⟩⟩
    simp

-- `range f` bounded above: `c • ⨆ f ≤ ⨆ (c • f)`.
theorem smul_sup_le {ι : Type u_1} (c : ℝ) (f : ι → ℝ) (hc : (0 : ℝ) < c)
    (hB : BddAbove (Set.range f)) :
    c • ⨆ (i : ι), f i ≤ ⨆ (i : ι), (c • f) i := by
  by_cases hne : (Set.range f).Nonempty
  · have hB2 : BddAbove (Set.range (c • f)) := by
      obtain ⟨U, hU⟩ := hB
      refine ⟨c • U, ?_⟩
      intro y hy
      obtain ⟨i, rfl⟩ := hy
      simpa using mul_le_mul_of_nonneg_left (hU (Set.mem_range.2 ⟨i, rfl⟩)) hc.le
    haveI : Nonempty ι := by
      obtain ⟨y, hy⟩ := hne
      obtain ⟨i, rfl⟩ := hy
      exact ⟨i⟩
    have hdiv : ∀ i, f i ≤ (⨆ (j : ι), (c • f) j) / c := by
      intro i
      have hl : (c • f) i ≤ ⨆ (j : ι), (c • f) j := le_ciSup hB2 i
      simpa [mul_comm] using (le_div_iff₀' hc).mpr (by simpa [mul_comm] using hl)
    have hsup_le : (⨆ (i : ι), f i) ≤ (⨆ (j : ι), (c • f) j) / c := ciSup_le hdiv
    calc
      c • ⨆ (i : ι), f i = c * ⨆ (i : ι), f i := by ring
      _ ≤ c * ((⨆ (j : ι), (c • f) j) / c) := by
        simpa using mul_le_mul_of_nonneg_left hsup_le hc.le
      _ = ⨆ (j : ι), (c • f) j := by field_simp [hc.ne']
  · haveI : IsEmpty ι := ⟨fun i => hne ⟨f i, Set.mem_range.2 ⟨i, rfl⟩⟩⟩
    simp

-- `range f` not bounded above: `range (c • f)` is not bounded above either.
theorem not_bdd_above_smul {ι : Type u_1} (c : ℝ) (f : ι → ℝ) (hc : (0 : ℝ) < c)
    (hN : ¬ BddAbove (Set.range f)) :
    ¬ BddAbove (Set.range (c • f)) := by
  by_contra h2
  obtain ⟨U, hU⟩ := h2
  have hU' : ∃ y ∈ Set.range f, U / c < y := by
    by_contra h
    push Not at h
    exact hN ⟨U / c, fun {a} ha => h a ha⟩
  obtain ⟨y, hy, hyU⟩ := hU'
  obtain ⟨i, rfl⟩ := hy
  have hscal : U < f i * c := by
    calc
      U = (U / c) * c := by field_simp [hc.ne']
      _ < f i * c := by simpa [mul_comm] using mul_lt_mul_of_pos_left hyU hc
  have hUy : f i * c ≤ U := by simpa [mul_comm] using hU (Set.mem_range.2 ⟨i, rfl⟩)
  exact lt_irrefl (f i * c) (lt_of_le_of_lt hUy hscal)

theorem solution {ι : Type u_1} (c : ℝ) (f : ι → ℝ) (hc : (0 : ℝ) < c) :
  ⨆ (i : ι), (c • f) i = c • ⨆ (i : ι), f i := by
  by_cases hB : BddAbove (Set.range f)
  · exact le_antisymm (sup_smul_le c f hc hB) (smul_sup_le c f hc hB)
  · rw [Real.iSup_of_not_bddAbove hB,
      Real.iSup_of_not_bddAbove (not_bdd_above_smul c f hc hB), smul_zero]
end P2MHole01_1b3c490a

/-- A positive scalar commutes past a supremum over an index type:
`⨆ i, (c • f) i = c • ⨆ i, f i`. This is the factor `1/t` being pulled out of the
supremum in the gap; it is the one step not already in the library (Mathlib has only the
one-sided `smul_iInf_le`). -/
-- riskiest
lemma sup_smul {ι : Type*} (c : ℝ) (f : ι → ℝ) (hc : 0 < c) : ⨆ i, (c • f) i = c • ⨆ i, f i := by
  (first | exact P2MHole01_1b3c490a.solution c f hc | (apply P2MHole01_1b3c490a.solution <;> assumption))

namespace P2MHole02_36f7c318
universe u_1
set_option linter.style.haveILetI false

theorem solution {ι : Type u_1} (f : ι → ℝ) : ⨅ (i : ι), (-f) i = -⨆ (i : ι), f i := by
  by_cases hne : Nonempty ι
  · -- ι nonempty
    by_cases hb : BddAbove (Set.range f)
    · -- range f bounded above: real inf/sup
      have hbb : BddBelow (Set.range (-f)) := by
        obtain ⟨c, hc⟩ := hb
        use -c
        intro x hx
        obtain ⟨i, rfl⟩ := hx
        rw [Pi.neg_apply]
        exact (neg_le_neg_iff).mpr (hc (Set.mem_range_self i))
      apply le_antisymm
      · -- LHS ≤ RHS : ⨅ i, -f i ≤ -(⨆ i, f i)
        have h1 : ∀ a, f a ≤ -(⨅ i, (-f) i) := by
          intro a
          rw [le_neg]
          calc
            (⨅ i, (-f) i) ≤ (-f) a := (ciInf_le hbb) a
            _ = -(f a) := Pi.neg_apply f a
        exact (le_neg).mpr (ciSup_le h1)
      · -- RHS ≤ LHS : -(⨆ i, f i) ≤ ⨅ i, -f i
        have h2 : ∀ a, -(⨆ i, f i) ≤ (-f) a := by
          intro a
          rw [Pi.neg_apply]
          exact (neg_le_neg_iff).mpr ((le_ciSup hb) a)
        exact le_ciInf h2
    · -- range f not bounded above: both sides are 0
      have hnb : ¬ BddBelow (Set.range (-f)) := by
        intro hbb
        have : BddAbove (Set.range f) := by
          obtain ⟨b, hb2⟩ := hbb
          use -b
          intro x hx
          obtain ⟨i, rfl⟩ := hx
          simpa using (le_neg).mp (hb2 (Set.mem_range_self i))
        exact hb this
      have hL : (⨅ i, (-f) i) = 0 := by
        rw [← sInf_range]
        exact Real.sInf_of_not_bddBelow hnb
      have hR : (⨆ i, f i) = 0 := by
        rw [← sSup_range]
        exact Real.sSup_of_not_bddAbove hb
      rw [hL, hR]
      norm_num
  · -- ι empty: both sides are 0
    haveI : IsEmpty ι := ⟨fun i => hne ⟨i⟩⟩
    have hL : (⨅ i, (-f) i) = 0 := by
      rw [Real.iInf_of_isEmpty]
    have hR : (⨆ i, f i) = 0 := by
      rw [Real.iSup_of_isEmpty]
    rw [hL, hR]
    norm_num
end P2MHole02_36f7c318

/-- Flipping signs turns an infimum into the negated supremum:
`⨅ i, (-f) i = -⨆ i, f i`. Used to convert the `min_j (Aᵀp)_j` term into `-max_i (Az)_i`. -/
lemma sup_neg {ι : Type*} (f : ι → ℝ) : ⨅ i, (-f) i = -⨆ i, f i := by
  (first | exact P2MHole02_36f7c318.solution f | (apply P2MHole02_36f7c318.solution <;> assumption))

/-- Eq. (4), p.2 (arXiv:2610.08768, version of November 3, 2026, sha256 977c34b6…): for skew-symmetric
`A` and `t ≥ 1`, `Gap_A(z_t/t, z_t/t) = (2/t) max_i (Az_t)_i`.

**Formalization Note.** Stated for an arbitrary real vector `z` on a nonempty finite action type,
which covers every count vector of a synchronized run. -/
theorem solution {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) (hA : Aᵀ = -A)
    (z : ι → ℝ) (t : ℕ) (ht : 1 ≤ t) :
    gap A (fun a => z a / (t : ℝ)) (fun a => z a / (t : ℝ)) = 2 / (t : ℝ) * ⨆ i, (A *ᵥ z) i := by
  -- the factor c = 1/t is strictly positive
  let c := (1 / (t : ℝ) : ℝ)
  have hc : 0 < c := by
    have hpos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
    exact one_div_pos.mpr hpos
  -- the empirical vector z / t is the scaled vector c • z
  have hp : (fun a : ι => z a / (t : ℝ)) = c • z := by
    ext a
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  -- skew-symmetry gives Aᵀz = -(Az)
  have hA' : Aᵀ *ᵥ z = -(A *ᵥ z) := by
    rw [hA, Matrix.neg_mulVec]
  -- sup term: max_i (A (z/t))_i = c • max_i (Az)_i
  have hsup : ⨆ i, (A *ᵥ (fun a => z a / (t : ℝ))) i = c • ⨆ i, (A *ᵥ z) i := by
    calc
      _ = ⨆ i, (A *ᵥ (c • z)) i := by rw [hp]
      _ = ⨆ i, (c • (A *ᵥ z)) i := by rw [Matrix.mulVec_smul]
      _ = c • ⨆ i, (A *ᵥ z) i := sup_smul c (A *ᵥ z) hc
  -- inf term: min_j (Aᵀ (z/t))_j = -(c • max_i (Az)_i)
  have hinf : ⨅ j, (Aᵀ *ᵥ (fun a => z a / (t : ℝ))) j = -(c • ⨆ i, (A *ᵥ z) i) := by
    calc
      _ = ⨅ j, (Aᵀ *ᵥ (c • z)) j := by rw [hp]
      _ = ⨅ j, (c • (Aᵀ *ᵥ z)) j := by rw [Matrix.mulVec_smul]
      _ = ⨅ j, (c • (-(A *ᵥ z))) j := by rw [hA']
      _ = ⨅ j, (-(c • (A *ᵥ z))) j := by rw [smul_neg]
      _ = -⨆ j, (c • (A *ᵥ z)) j := sup_neg (c • (A *ᵥ z))
      _ = -(c • ⨆ i, (A *ᵥ z) i) := by congr; exact sup_smul c (A *ᵥ z) hc
  -- gap = sup - inf = c•M - (-(c•M)) = 2c•M = (2/t) M
  unfold gap
  rw [hsup, hinf]
  ring
