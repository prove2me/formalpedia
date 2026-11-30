-- Prove2me | solution 1 for ScholtesStab.step4_negIndex_le
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-28T10:35:12.808588+00:00
-- url     : https://prove2.me/submissions/362f7fc5-c2e1-47c8-b6a5-d8c4a52bd51f

import Mathlib
import Definitions.hex_4b.hex_27.Def_ScholtesStab_MPCC
import Definitions.hex_43.hex_2d.Def_ScholtesStab_negIndex

open ScholtesStab

namespace P2MHole01_ed545d7e
/-- `sSup` of a bounded set `S` of natural numbers is the least upper bound:
if every `a ∈ S` satisfies `a ≤ b`, then `sSup S ≤ b`.
(`Nat.instSupSet` defines `sSup S` as `Nat.find` of the least bounding index.) -/
lemma sSup_nat_le_of_ub (S : Set ℕ) (hB : BddAbove S) (b : ℕ) (hb : ∀ a ∈ S, a ≤ b) : sSup S ≤ b := by
  dsimp [sSup]
  letI hp : Decidable (BddAbove S) := Classical.dec _
  letI hq : DecidablePred (fun n : ℕ => ∀ a ∈ S, a ≤ n) := fun n => Classical.dec _
  split_ifs with h
  · have hlt : b < Nat.find h → False := by
      intro hlt
      exact (Nat.find_min h hlt) hb
    exact Nat.le_of_not_lt hlt
  · contradiction

/-- `sSup` of a set `S` of natural numbers is an upper bound of its elements
(assuming `S` is bounded above). -/
lemma sSup_nat_ge_mem (S : Set ℕ) (hB : BddAbove S) (a : ℕ) (ha : a ∈ S) : a ≤ sSup S := by
  dsimp [sSup]
  letI hp : Decidable (BddAbove S) := Classical.dec _
  letI hq : DecidablePred (fun n : ℕ => ∀ a ∈ S, a ≤ n) := fun n => Classical.dec _
  split_ifs with h
  · exact (Nat.find_spec h) a ha
  · contradiction

theorem solution {n : ℕ} (B : E n →L[ℝ] E n →L[ℝ] ℝ) (T' : Submodule ℝ (E n)) :
  ∃ W' ≤ T', Module.finrank ℝ ↥W' = negIndex B T' ∧ ∀ ξ ∈ W', ξ ≠ (0 : E n) → (B ξ) ξ < (0 : ℝ) := by
  set S := {k : ℕ | ∃ W ≤ T', Module.finrank ℝ W = k ∧ ∀ ξ ∈ W, ξ ≠ 0 → B ξ ξ < 0} with hS
  set m := Module.finrank ℝ ↥T' with hm
  have hSsub : ∀ k ∈ S, k ≤ m := by
    intro k hk
    obtain ⟨W, hW, hWfd, _⟩ := hk
    have hle : Module.finrank ℝ ↥W ≤ m := by simpa [hm] using Submodule.finrank_mono hW
    rw [← hWfd]
    exact hle
  have h0 : 0 ∈ S := by
    refine ⟨⊥, bot_le, ⟨finrank_bot ℝ (E n), by
      intro ξ hξ hne
      have hz : ξ = 0 := (Submodule.mem_bot (R := ℝ) (x := ξ)).mp hξ
      subst hz
      exact (hne rfl).elim⟩⟩
  have hbdd : BddAbove S := ⟨m, hSsub⟩
  letI decS : DecidablePred (· ∈ S) := fun k => Classical.dec (k ∈ S)
  set F := (Finset.range (m + 1)).filter (· ∈ S) with hF
  have hF0 : 0 ∈ F := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), h0⟩
  have hFne : F.Nonempty := Finset.nonempty_def.mpr ⟨0, hF0⟩
  have hkF : ∀ k ∈ S, k ∈ F := by
    intro k hk
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hSsub k hk)), hk⟩
  have hm' : F.max' hFne ∈ S := by
    have := Finset.max'_mem F hFne
    rw [Finset.mem_filter] at this
    exact this.2
  have hmem : sSup S ∈ S := by
    have h1 : sSup S ≤ F.max' hFne := sSup_nat_le_of_ub S hbdd (F.max' hFne) (fun a ha => Finset.le_max' F a (hkF a ha))
    have h2 : F.max' hFne ≤ sSup S := sSup_nat_ge_mem S hbdd (F.max' hFne) hm'
    rw [le_antisymm h1 h2]
    exact hm'
  obtain ⟨W₀, hW₀, hW₀fd, hW₀neg⟩ := hmem
  refine ⟨W₀, hW₀, hW₀fd, hW₀neg⟩
end P2MHole01_ed545d7e

/-- `negIndex B T` is attained: there is a `B`-negative-definite subspace `W' ≤ T` of
dimension exactly `negIndex B T`. (The defining set of `ℕ`-valued `sSup` is nonempty
(contains `0`) and bounded by `finrank ℝ T`, hence finite, so the supremum is the maximum.) -/
theorem negIndex_witness {n : ℕ} (B : E n →L[ℝ] E n →L[ℝ] ℝ) (T' : Submodule ℝ (E n)) :
    ∃ W' : Submodule ℝ (E n), W' ≤ T' ∧ Module.finrank ℝ W' = negIndex B T' ∧
      ∀ ξ ∈ W', ξ ≠ 0 → B ξ ξ < 0 := by
  (first | exact P2MHole01_ed545d7e.solution B T' | (apply P2MHole01_ed545d7e.solution <;> assumption))

namespace P2MHole02_90e781b2
theorem solution {n : ℕ} (T T' : Submodule ℝ (E n)) (hTT' : T ≤ T') :
  ∃ (D : Submodule ℝ (E n)), T ⊓ D = ⊥ ∧ T ⊔ D = T' := by
  rcases T.exists_isCompl with ⟨t, ht⟩
  have h1 : T ⊓ t = ⊥ := ht.inf_eq_bot
  have h2 : T ⊔ t = ⊤ := ht.sup_eq_top
  refine ⟨t ⊓ T', ?_, ?_⟩
  · rw [←inf_assoc, h1]
    simp
  · have hm : (T ⊔ t) ⊓ T' = T ⊔ t ⊓ T' := sup_inf_assoc_of_le t hTT'
    rw [←hm, h2]
    simp
end P2MHole02_90e781b2

/-- A subspace `T ≤ T'` of `ℝⁿ` has a complement `D` inside `T'`, i.e. `T' = T ⊕ D`. -/
theorem negIndex_exists_compl_sub {n : ℕ} (T T' : Submodule ℝ (E n)) (hTT' : T ≤ T') :
    ∃ D : Submodule ℝ (E n), T ⊓ D = ⊥ ∧ T ⊔ D = T' := by
  (first | exact P2MHole02_90e781b2.solution T T' hTT' | (apply P2MHole02_90e781b2.solution <;> assumption))

namespace P2MHole03_992e0ea3
variable {n : ℕ}

/-- Each element of `T ⊔ D` has a unique decomposition `t + d` with `t ∈ T`, `d ∈ D`,
when `T ⊓ D = ⊥`. -/
theorem decomp_unique {T D : Submodule ℝ (E n)} (hInf : T ⊓ D = ⊥) :
    ∀ x : ↥(T ⊔ D), ∃ p : ↥T × ↥D, (↑p.1 : E n) + ↑p.2 = x ∧
      ∀ q : ↥T × ↥D, (↑q.1 : E n) + ↑q.2 = x → q = p := by
  intro x
  obtain ⟨t, ht, d, hd, h⟩ := Submodule.mem_sup.1 x.2
  refine ⟨⟨⟨t, ht⟩, ⟨d, hd⟩⟩, ?_, ?_⟩
  · simpa using h
  · intro q hq
    have H : (↑q.1 : E n) + ↑q.2 = (↑t : E n) + (↑d : E n) := by simpa using hq.trans h.symm
    have hdq : (↑q.1 : E n) - (↑t : E n) = (↑d : E n) - (↑q.2 : E n) := by
      calc
        (↑q.1 : E n) - (↑t : E n) = (↑q.1 : E n) + (↑q.2 : E n) - (↑t : E n) - (↑q.2 : E n) := by abel
        _ = (↑t : E n) + (↑d : E n) - (↑t : E n) - (↑q.2 : E n) := by rw [H]
        _ = (↑d : E n) - (↑q.2 : E n) := by abel
    have hT : (↑q.1 : E n) - (↑t : E n) ∈ T := T.sub_mem q.1.2 ht
    have hD : (↑q.1 : E n) - (↑t : E n) ∈ D := by rw [hdq]; exact D.sub_mem hd q.2.2
    have hbot : (↑q.1 : E n) - (↑t : E n) ∈ T ⊓ D := Submodule.mem_inf.2 ⟨hT, hD⟩
    have hzero : (↑q.1 : E n) - (↑t : E n) = 0 := by simpa [hInf] using hbot
    have htq : q.1 = ⟨t, ht⟩ := Subtype.ext (sub_eq_zero.mp hzero)
    have hq2 : (↑q.2 : E n) = (↑d : E n) := by simpa [htq] using H
    apply Prod.ext
    · exact htq
    · exact Subtype.ext hq2

/-- The sum `t + d` of `t ∈ T`, `d ∈ D` lies in `T ⊔ D` (no hypothesis needed). -/
theorem g_mem {T D : Submodule ℝ (E n)} (p : ↥T × ↥D) :
    (↑p.1 : E n) + (↑p.2 : E n) ∈ T ⊔ D := by
  refine Submodule.mem_sup.2 ⟨p.1.1, p.1.2, ?_⟩
  exact ⟨p.2.1, p.2.2, rfl⟩

/-- The sum map `(t, d) ↦ t + d` is a linear equivalence when `T ⊓ D = ⊥`. -/
noncomputable def sumMap_equiv {T D : Submodule ℝ (E n)} (hInf : T ⊓ D = ⊥) :
    (↥T × ↥D) ≃ₗ[ℝ] ↥(T ⊔ D) := by
  have hdecomp : ∀ x : ↥(T ⊔ D), ∃ p : ↥T × ↥D, (↑p.1 : E n) + ↑p.2 = x := by
    intro x
    obtain ⟨p, hp, hq⟩ := decomp_unique hInf x
    exact ⟨p, hp⟩
  let f : ↥(T ⊔ D) → ↥T × ↥D := fun x => Classical.choose (hdecomp x)
  let g : (↥T × ↥D) → ↥(T ⊔ D) := fun p => ⟨(↑p.1 : E n) + ↑p.2, g_mem p⟩
  let g_zero : ZeroHom (↥T × ↥D) (↥(T ⊔ D)) := by
    refine ZeroHom.mk g ?_
    simp [g]
  let g_add : AddMonoidHom (↥T × ↥D) (↥(T ⊔ D)) := by
    refine AddMonoidHom.mk g_zero ?_
    intro x y
    change g (x + y) = g x + g y
    simp [g]
    abel
  let g_lin : (↥T × ↥D) →ₛₗ[RingHom.id ℝ] ↥(T ⊔ D) := by
    refine LinearMap.mk g_add ?_
    intro c x
    change g (c • x) = c • g x
    simp [g]
  refine LinearEquiv.mk g_lin f ?_ ?_
  · intro p
    obtain ⟨p0, hp0, huniq⟩ := decomp_unique hInf (g p)
    have hp : (↑p.1 : E n) + ↑p.2 = ↑(g p) := by simp [g]
    have hp_p0 : p = p0 := huniq p hp
    have hf_p0 : f (g p) = p0 := huniq (f (g p)) (Classical.choose_spec (hdecomp (g p)))
    exact (hf_p0.trans hp_p0.symm)
  · intro x
    apply Subtype.ext
    exact Classical.choose_spec (hdecomp x)

theorem solution {n : ℕ} (T D T' : Submodule ℝ (E n)) (hInf : T ⊓ D = ⊥) (hSum : T ⊔ D = T') :
  Module.finrank ℝ ↥T' = Module.finrank ℝ ↥T + Module.finrank ℝ ↥D := by
  rw [← hSum]
  have e : (↥T × ↥D) ≃ₗ[ℝ] ↥(T ⊔ D) := sumMap_equiv hInf
  rw [← (LinearEquiv.finrank_eq e)]
  exact Module.finrank_prod
end P2MHole03_992e0ea3

/-- Direct-sum dimension: `T' = T ⊕ D` (i.e. `T ⊓ D = ⊥` and `T ⊔ D = T'`) implies
`finrank T' = finrank T + finrank D`. -/
theorem negIndex_directSum_finrank {n : ℕ} (T D T' : Submodule ℝ (E n))
    (hInf : T ⊓ D = ⊥) (hSum : T ⊔ D = T') :
    Module.finrank ℝ T' = Module.finrank ℝ T + Module.finrank ℝ D := by
  (first | exact P2MHole03_992e0ea3.solution T D T' hInf hSum | (apply P2MHole03_992e0ea3.solution <;> assumption))

namespace P2MHole04_925289d3
theorem solution {n : ℕ} (W' T T' D : Submodule ℝ (E n)) (hW'le : W' ≤ T') (hInf : T ⊓ D = ⊥)
  (hSum : T ⊔ D = T') : Module.finrank ℝ ↥(W' ⊓ T) ≥ Module.finrank ℝ ↥W' - Module.finrank ℝ ↥D := by
  -- T ≤ T'.
  have hTle : T ≤ T' := by
    rw [← hSum]
    exact le_sup_left
  -- W' ⊔ T ≤ T'.
  have hWTle : W' ⊔ T ≤ T' := sup_le hW'le hTle
  -- Inclusion–exclusion for W' and T:
  -- finrank (W' ⊔ T) + finrank (W' ⊓ T) = finrank W' + finrank T.
  have hIE1 : Module.finrank ℝ ↥(W' ⊔ T) + Module.finrank ℝ ↥(W' ⊓ T) =
      Module.finrank ℝ ↥W' + Module.finrank ℝ ↥T :=
    Submodule.finrank_sup_add_finrank_inf_eq W' T
  -- Inclusion–exclusion for T and D:
  have hIE2 : Module.finrank ℝ ↥(T ⊔ D) + Module.finrank ℝ ↥(T ⊓ D) =
      Module.finrank ℝ ↥T + Module.finrank ℝ ↥D :=
    Submodule.finrank_sup_add_finrank_inf_eq T D
  -- Using T ⊓ D = ⊥ and T ⊔ D = T': finrank T' = finrank T + finrank D.
  have hIE2' : Module.finrank ℝ ↥T' = Module.finrank ℝ ↥T + Module.finrank ℝ ↥D := by
    rw [hSum, hInf, finrank_bot, add_zero] at hIE2
    exact hIE2
  -- finrank (W' ⊔ T) ≤ finrank T'.
  have hMono : Module.finrank ℝ ↥(W' ⊔ T) ≤ Module.finrank ℝ ↥T' :=
    Submodule.finrank_mono hWTle
  -- Arithmetic: from the two inclusion–exclusion equalities and the monotonicity,
  -- finrank W' ≤ finrank (W' ⊓ T) + finrank D.
  have hArith : Module.finrank ℝ ↥W' ≤ Module.finrank ℝ ↥(W' ⊓ T) + Module.finrank ℝ ↥D := by
    omega
  -- Convert to the truncated subtraction form.
  omega
end P2MHole04_925289d3

/-- Transfer dimension: a subspace `W' ≤ T'` of `T' = T ⊕ D` meets `T` in
`W' ⊓ T` of dimension at least `finrank W' − finrank D` (the part of `W'` lost in the
intersection lies in the `D`-component). -/
-- riskiest
theorem negIndex_inter_finrank {n : ℕ} (W' T T' D : Submodule ℝ (E n))
    (hW'le : W' ≤ T') (hInf : T ⊓ D = ⊥) (hSum : T ⊔ D = T') :
    Module.finrank ℝ ↥(W' ⊓ T) ≥ Module.finrank ℝ W' - Module.finrank ℝ D := by
  (first | exact P2MHole04_925289d3.solution W' T T' D hW'le hInf hSum | (apply P2MHole04_925289d3.solution <;> assumption))

/-- Negative definiteness passes to `W' ⊓ T ⊆ W'`. -/
theorem negIndex_inter_negDef {n : ℕ} (B : E n →L[ℝ] E n →L[ℝ] ℝ) (W' T : Submodule ℝ (E n))
    (hB' : ∀ ξ ∈ W', ξ ≠ 0 → B ξ ξ < 0) :
    ∀ ξ ∈ (W' ⊓ T), ξ ≠ 0 → B ξ ξ < 0 := by
  rintro ξ ⟨hξ, _⟩ hne
  exact hB' ξ hξ hne

/-- Negative index under enlarging the subspace (Theorem 1, Step 4, p.20, stated
additively): `negIndex B T' + dim T ≤ negIndex B T + dim T'`. -/
theorem solution {n : ℕ} (B : E n →L[ℝ] E n →L[ℝ] ℝ) (T T' : Submodule ℝ (E n))
    (hTT' : T ≤ T') :
    negIndex B T' + Module.finrank ℝ T ≤ negIndex B T + Module.finrank ℝ T' := by
  obtain ⟨W', hW'le, hW'fin, hB'⟩ := negIndex_witness B T'
  obtain ⟨D, hDisj, hSum⟩ :
      ∃ D : Submodule ℝ (E n), T ⊓ D = ⊥ ∧ T ⊔ D = T' := negIndex_exists_compl_sub T T' hTT'
  have hDim := negIndex_inter_finrank W' T T' D hW'le hDisj hSum
  rw [hW'fin] at hDim
  set S : Set ℕ := {k | ∃ W : Submodule ℝ (E n), W ≤ T ∧ Module.finrank ℝ W = k ∧
      ∀ ξ ∈ W, ξ ≠ 0 → B ξ ξ < 0}
  have hmem : Module.finrank ℝ ↥(W' ⊓ T) ∈ S :=
    ⟨W' ⊓ T, inf_le_right, rfl, negIndex_inter_negDef B W' T hB'⟩
  have hBdd : BddAbove S :=
    ⟨Module.finrank ℝ (E n), fun k hk => by
      obtain ⟨W, _, rfl, _⟩ := hk
      exact Submodule.finrank_le W⟩
  have hMid : Module.finrank ℝ ↥(W' ⊓ T) ≤ negIndex B T :=
    le_csSup hBdd hmem
  have hDsum := negIndex_directSum_finrank T D T' hDisj hSum
  have hSub : negIndex B T' - Module.finrank ℝ D ≤ negIndex B T := le_trans hDim hMid
  omega
