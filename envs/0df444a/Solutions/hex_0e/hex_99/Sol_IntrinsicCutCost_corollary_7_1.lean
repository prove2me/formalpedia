-- Prove2me | solution 1 for IntrinsicCutCost.corollary_7_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:03:47.911929+00:00
-- url     : https://prove2.me/submissions/81cb29af-d1e9-4df9-9b84-29b97711164a

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_b3.hex_18.Def_IntrinsicCutCost_Clifford
import Theorems.hex_3c.hex_d6.Thm_IntrinsicCutCost_theorem_3_5

open IntrinsicCutCost
open Matrix


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

lemma c71_mem_edgeBoundary {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : Finset V) (e : Sym2 V) :
    e ∈ edgeBoundary G L ↔ e ∈ G.edgeSet ∧ ∃ u v, e = s(u, v) ∧ u ∈ L ∧ v ∉ L := by
  classical
  unfold edgeBoundary
  rw [Finset.mem_filter]
  simp

/-- A region with positive `χ` forces depth: `χ ≤ 2 depth |∂L|` with `|∂L| > 0`. -/
lemma c71_region {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (L : Finset V)
    (hpos : (0 : ℝ) < chi C.space (dataIn pos L : Set D)) :
    0 < (edgeBoundary G L).card ∧
      (chi C.space (dataIn pos L : Set D) : ℝ) ≤ 2 * c.depth * (edgeBoundary G L).card := by
  obtain ⟨_, h35b, h35c⟩ := theorem_3_5 G pos C hC hI c hex
  have hb : 0 < (edgeBoundary G L).card := by
    by_contra h0
    push Not at h0
    have := h35c L (Finset.card_eq_zero.mp (by omega))
    rw [this] at hpos
    simp at hpos
  refine ⟨hb, ?_⟩
  have hbR : (0 : ℝ) < (edgeBoundary G L).card := by exact_mod_cast hb
  have hkap : (chi C.space (dataIn pos L : Set D) : ℝ) / (edgeBoundary G L).card ≤
      kappa G pos C.space := by
    unfold kappa
    exact le_ciSup (f := fun L' : {L' : Finset V // 0 < (edgeBoundary G L').card} =>
      (chi C.space (dataIn pos L'.1 : Set D) : ℝ) / ((edgeBoundary G L'.1).card : ℝ))
      (Finite.bddAbove_range _) ⟨L, hb⟩
  have := (div_le_iff₀ hbR).mp (hkap.trans (by linarith : kappa G pos C.space ≤ 2 * c.depth))
  linarith

/-- The first `r` rows of the patch. -/
def c71_rows (m r : ℕ) : Finset (Fin m × Fin m) := Finset.univ.filter fun v => (v.1 : ℕ) < r

lemma c71_boundary_rows (m b r : ℕ) (hb : 1 ≤ b) (G : SimpleGraph (Fin m × Fin m)) (hG : RangeLE G b) :
    (edgeBoundary G (c71_rows m r)).card ≤ b * m * b * (2 * b + 1) := by
  classical
  set P := (Finset.univ : Finset ((Fin m × Fin m) × (Fin m × Fin m))).filter fun p =>
    (p.1.1 : ℕ) < r ∧ r ≤ (p.2.1 : ℕ) ∧ (p.2.1 : ℕ) ≤ p.1.1 + b ∧
      (p.1.2 : ℕ) ≤ p.2.2 + b ∧ (p.2.2 : ℕ) ≤ p.1.2 + b
  have hsub : edgeBoundary G (c71_rows m r) ⊆ P.image (fun p => s(p.1, p.2)) := by
    intro e he
    rw [c71_mem_edgeBoundary] at he
    obtain ⟨heG, u, v, rfl, hu, hv⟩ := he
    have hadj : G.Adj u v := (SimpleGraph.mem_edgeSet G).mp heG
    have hd := hG u v hadj
    simp only [chebDist, max_le_iff] at hd
    simp only [c71_rows, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu hv
    rw [Finset.mem_image]
    refine ⟨(u, v), ?_, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcard : P.card ≤ b * m * b * (2 * b + 1) := by
    have hinj := Finset.card_le_card_of_injOn
      (s := P) (t := (Finset.univ : Finset (Fin b × Fin m × Fin b × Fin (2 * b + 1))))
      (fun p => if h : (p.1.1 : ℕ) < r ∧ r ≤ (p.2.1 : ℕ) ∧ (p.2.1 : ℕ) ≤ p.1.1 + b ∧
          (p.1.2 : ℕ) ≤ p.2.2 + b ∧ (p.2.2 : ℕ) ≤ p.1.2 + b then
        (⟨r - 1 - p.1.1, by omega⟩, p.1.2, ⟨p.2.1 - r, by omega⟩, ⟨p.2.2 + b - p.1.2, by omega⟩)
        else (⟨0, by omega⟩, p.1.2, ⟨0, by omega⟩, ⟨0, by omega⟩))
      (fun _ _ => Finset.mem_univ _)
      (by
        intro p hp q hq hpq
        simp only [P, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
        simp only [dif_pos hp, dif_pos hq, Prod.mk.injEq, Fin.mk.injEq] at hpq
        obtain ⟨h1, h2, h3, h4⟩ := hpq
        have e1 : p.1 = q.1 := Prod.ext (Fin.ext (by omega)) h2
        have e2 : p.2 = q.2 := Prod.ext (Fin.ext (by omega)) (Fin.ext (by rw [e1] at h4; omega))
        exact Prod.ext e1 e2)
    rw [Finset.card_univ] at hinj
    simpa [Fintype.card_prod, Fintype.card_fin, mul_assoc] using hinj
  calc (edgeBoundary G (c71_rows m r)).card ≤ (P.image (fun p => s(p.1, p.2))).card :=
        Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le
    _ ≤ _ := hcard

/-- Corollary 7.1 (arXiv:2609.39705v2, p. 29, eq. (7.1)): let `S` be a stabilizer space on `n`
data qubits with `χ_U(S) ≥ γ|U|` for every `U` with `0 < |U| ≤ ηn/2`, where `γ > 0`,
`0 < η ≤ 1`, `ηn ≥ 2`.  Every exact circuit of Definition 2.2 on an `N`-site square patch
(`N = m²`) whose hardware edges join sites at Chebyshev distance at most a positive integer `b`
(edges may be missing) satisfies
`depth(C) ≥ min{γη/(8b²(2b + 1)), η/4} · n/√N`. -/
theorem solution {D : Type} [Fintype D] [DecidableEq D]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (γ η : ℝ) (hγ : 0 < γ)
    (hη : 0 < η ∧ η ≤ 1) (hηn : 2 ≤ η * Fintype.card D)
    (hχ : ∀ U : Finset D, 0 < U.card → (U.card : ℝ) ≤ η * Fintype.card D / 2 →
      γ * U.card ≤ (chi C.space (U : Set D) : ℝ))
    (m b : ℕ) (hb : 1 ≤ b) (G : SimpleGraph (Fin m × Fin m)) (hG : RangeLE G b)
    (pos : D ↪ Fin m × Fin m) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    min (γ * η / (8 * b ^ 2 * (2 * b + 1))) (η / 4) *
        (Fintype.card D / Real.sqrt (Fintype.card (Fin m × Fin m))) ≤ (c.depth : ℝ) := by
  classical
  obtain ⟨hη0, hη1⟩ := hη
  set n : ℝ := (Fintype.card D : ℝ) with hn
  have hn2 : 2 ≤ n := by nlinarith
  have hcardD : 0 < Fintype.card D := by
    have : (0 : ℝ) < Fintype.card D := by linarith
    exact_mod_cast this
  obtain ⟨q0⟩ : Nonempty D := Fintype.card_pos_iff.mp hcardD
  have hm : 0 < m := by
    have := (pos q0).1.2
    omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : Real.sqrt (Fintype.card (Fin m × Fin m)) = m := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg m)]
  rw [hsq]
  -- depth ≥ 1
  have hdepth1 : (1 : ℝ) ≤ c.depth := by
    have hU1 : dataIn pos {pos q0} = {q0} := by
      ext q
      simp [dataIn, pos.injective.eq_iff]
    have hchi1 := hχ {q0} (by simp) (by simp; linarith)
    have hpos1 : (0 : ℝ) < chi C.space (dataIn pos {pos q0} : Set D) := by
      rw [hU1]
      have : (0 : ℝ) < γ * ({q0} : Finset D).card := by simp [hγ]
      linarith
    obtain ⟨hb1, hle1⟩ := c71_region G pos C hC hI c hex {pos q0} hpos1
    have : (0 : ℝ) < c.depth := by
      by_contra h0
      push Not at h0
      have hd0 : (c.depth : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
      rw [hd0] at hle1
      linarith
    have : 0 < c.depth := by exact_mod_cast this
    exact_mod_cast this
  by_cases hcase : (m : ℝ) ≤ η * n / 4
  · set f : ℕ → ℕ := fun r => (dataIn pos (c71_rows m r)).card with hf
    have hf0 : f 0 = 0 := by
      simp only [hf, Finset.card_eq_zero]
      ext q; simp [dataIn, c71_rows]
    have hfm : f m = Fintype.card D := by
      simp only [hf]
      have : dataIn pos (c71_rows m m) = Finset.univ := by
        ext q; simp [dataIn, c71_rows]
      rw [this, Finset.card_univ]
    have hfstep : ∀ r, f (r + 1) ≤ f r + m := by
      intro r
      simp only [hf]
      have hsub : dataIn pos (c71_rows m (r + 1)) ⊆
          dataIn pos (c71_rows m r) ∪ Finset.univ.filter (fun q => ((pos q).1 : ℕ) = r) := by
        intro q hq
        simp only [dataIn, c71_rows, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union] at hq ⊢
        omega
      have hrow : (Finset.univ.filter (fun q : D => ((pos q).1 : ℕ) = r)).card ≤ m := by
        have := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun q : D => ((pos q).1 : ℕ) = r))
          (t := (Finset.univ : Finset (Fin m))) (fun q => (pos q).2) (fun _ _ => Finset.mem_univ _)
          (by
            intro q1 h1 q2 h2 h12
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
            apply pos.injective
            exact Prod.ext (Fin.ext (by omega)) h12)
        simpa using this
      calc (dataIn pos (c71_rows m (r + 1))).card
          ≤ (dataIn pos (c71_rows m r) ∪ Finset.univ.filter (fun q => ((pos q).1 : ℕ) = r)).card :=
            Finset.card_le_card hsub
        _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_left hrow _)
    have hex' : ∃ r, η * n / 2 < (f (r + 1) : ℝ) := by
      refine ⟨m - 1, ?_⟩
      rw [show m - 1 + 1 = m by omega, hfm]
      nlinarith
    set r0 := Nat.find hex' with hr0
    have h1 : η * n / 2 < (f (r0 + 1) : ℝ) := Nat.find_spec hex'
    have h2 : (f r0 : ℝ) ≤ η * n / 2 := by
      rcases Nat.eq_zero_or_pos r0 with h0 | h0
      · rw [h0, hf0]; push_cast; nlinarith
      · obtain ⟨k, hk⟩ : ∃ k, r0 = k + 1 := ⟨r0 - 1, by omega⟩
        have := Nat.find_min hex' (show k < r0 by omega)
        push Not at this
        rw [hk]
        exact this
    have h3 : η * n / 4 < (f r0 : ℝ) := by
      have := hfstep r0
      have : (f (r0 + 1) : ℝ) ≤ f r0 + m := by exact_mod_cast this
      linarith
    have hUpos : 0 < (dataIn pos (c71_rows m r0)).card := by
      have : (0 : ℝ) < f r0 := by nlinarith
      exact_mod_cast this
    have hchi := hχ (dataIn pos (c71_rows m r0)) hUpos h2
    have hpos : (0 : ℝ) < chi C.space (dataIn pos (c71_rows m r0) : Set D) := by
      have : (0 : ℝ) < γ * (dataIn pos (c71_rows m r0)).card := by
        have : (0 : ℝ) < (dataIn pos (c71_rows m r0)).card := by exact_mod_cast hUpos
        positivity
      linarith
    obtain ⟨hbpos, hle⟩ := c71_region G pos C hC hI c hex (c71_rows m r0) hpos
    have hbd := c71_boundary_rows m b r0 hb G hG
    have hbdR : ((edgeBoundary G (c71_rows m r0)).card : ℝ) ≤ b * m * b * (2 * b + 1) := by
      exact_mod_cast hbd
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hdep : (0 : ℝ) ≤ c.depth := Nat.cast_nonneg _
    -- γ η n / 4 < 2 depth b² (2b+1) m
    have hmain : γ * η * n / 4 < 2 * c.depth * (b * m * b * (2 * b + 1)) := by
      have e1 : γ * (η * n / 4) < γ * (f r0 : ℝ) := mul_lt_mul_of_pos_left h3 hγ
      have e2 : 2 * (c.depth : ℝ) * (edgeBoundary G (c71_rows m r0)).card ≤
          2 * c.depth * (b * m * b * (2 * b + 1)) := by
        apply mul_le_mul_of_nonneg_left hbdR; positivity
      have e3 : γ * (f r0 : ℝ) ≤ chi C.space (dataIn pos (c71_rows m r0) : Set D) := hchi
      nlinarith
    have hden : (0 : ℝ) < 8 * b ^ 2 * (2 * b + 1) := by positivity
    calc min (γ * η / (8 * b ^ 2 * (2 * b + 1))) (η / 4) * (n / m)
        ≤ γ * η / (8 * b ^ 2 * (2 * b + 1)) * (n / m) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ c.depth := by
          rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
          nlinarith
  · push Not at hcase
    calc min (γ * η / (8 * b ^ 2 * (2 * b + 1))) (η / 4) * (n / m)
        ≤ η / 4 * (n / m) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ 1 := by
          rw [div_mul_div_comm, div_le_one (by positivity)]
          linarith
      _ ≤ c.depth := hdepth1
