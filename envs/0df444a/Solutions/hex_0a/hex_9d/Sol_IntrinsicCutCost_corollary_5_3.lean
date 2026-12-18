-- Prove2me | solution 1 for IntrinsicCutCost.corollary_5_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:56:27.872484+00:00
-- url     : https://prove2.me/submissions/90ff9c13-72ae-4919-8491-624cfdfaaf3b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_b3.hex_18.Def_IntrinsicCutCost_Clifford
import Definitions.hex_1f.hex_c2.Def_IntrinsicCutCost_Annulus
import Theorems.hex_23.hex_58.Thm_IntrinsicCutCost_theorem_5_1

open IntrinsicCutCost
open Matrix

open Filter in
/-- Corollary 5.3 (arXiv:2609.39705v2, p. 25, eq. (5.4)): counterexample to the local-expander
corollary of DBT (Corollary 1 of arXiv:2109.14599v1).  For any choice of Lemma C.1 expanders, the
codes `G_L` of Theorem 5.1 (indexed by `L + 1`, `L ∈ ℕ`) form a local-expander quantum LDPC family
(weight `≤ 132`, incidence `≤ 36`, local Cheeger constant `h_1 ≥ 1/18`) with two-dimensional
1-local Clifford extraction circuits on square patches of `N_L = (6L + 1)²` qubits in the DBT
model, of depth at most `13`, while `n_L/√N_L = (16L² + 8L)/(6L + 1) → ∞`; hence no bound
`depth(C_L) ≥ c · n_L/√N_L` with `c > 0` holds for all large `L`. -/
theorem solution (E : ∀ L : ℕ, SimpleGraph (AnnBlack (L + 1)))
    (hE : ∀ L, IsC1Expander (E L)) :
    ∃ (pos : ∀ L : ℕ, AnnQ (L + 1) ↪ Fin (6 * (L + 1) + 1) × Fin (6 * (L + 1) + 1))
      (c : ∀ L : ℕ, HwCircuit (gridGraph (6 * (L + 1) + 1) (6 * (L + 1) + 1)) (pos L)
        (Fin (annList (L + 1) (E L)).r → ZMod 2)),
      (∀ L : ℕ, (annList (L + 1) (E L)).WeightLE 132 ∧ (annList (L + 1) (E L)).IncidenceLE 36 ∧
        (∀ A : Finset (AnnQ (L + 1)), 0 < A.card →
          (A.card : ℝ) ≤ (Fintype.card (AnnQ (L + 1)) : ℝ) / 2 →
          (A.card : ℝ) / 18 ≤ edgeBdryCard (annList (L + 1) (E L)).tannerGraph A) ∧
        (c L).IsExact (annList (L + 1) (E L)) ∧ (c L).IsDBTCircuit ∧ (c L).depth ≤ 13 ∧
        (Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ) =
          (16 * ((L : ℝ) + 1) ^ 2 + 8 * (L + 1)) / (6 * (L + 1) + 1)) ∧
      Tendsto (fun L : ℕ => (Fintype.card (AnnQ (L + 1)) : ℝ) /
        Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ)) atTop atTop ∧
      ¬ ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ L in atTop,
        κ * ((Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ)) ≤
          ((c L).depth : ℝ) := by
  have key : ∀ L : ℕ, Fintype.card (AnnQ (L + 1)) = 16 * (L + 1) ^ 2 + 8 * (L + 1) ∧
      (annList (L + 1) (E L)).WeightLE 132 ∧ (annList (L + 1) (E L)).IncidenceLE 36 ∧
      (∀ A : Finset (AnnQ (L + 1)), 0 < A.card →
        (A.card : ℝ) ≤ (Fintype.card (AnnQ (L + 1)) : ℝ) / 2 →
        (A.card : ℝ) / 18 ≤ edgeBdryCard (annList (L + 1) (E L)).tannerGraph A) ∧
      ∃ (pos : AnnQ (L + 1) ↪ Fin (6 * (L + 1) + 1) × Fin (6 * (L + 1) + 1))
        (c : HwCircuit (gridGraph (6 * (L + 1) + 1) (6 * (L + 1) + 1)) pos
          (Fin (annList (L + 1) (E L)).r → ZMod 2)),
        c.IsExact (annList (L + 1) (E L)) ∧ c.IsDBTCircuit ∧ c.depth ≤ 13 := by
    intro L
    obtain ⟨h1, -, -, -, -, -, -, -, -, -, -, h12, h13, h14, h15⟩ :=
      theorem_5_1 (L + 1) (by omega) (E L) (hE L)
    exact ⟨h1, h12, h13, h14, h15⟩
  choose hcard hW hInc hexp pos c hc using key
  have hratio : ∀ L : ℕ, (Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ) =
      (16 * ((L : ℝ) + 1) ^ 2 + 8 * (L + 1)) / (6 * (L + 1) + 1) := by
    intro L
    rw [hcard L, Real.sqrt_sq (by positivity)]
    push_cast
    ring
  have hlow : ∀ L : ℕ, (L : ℝ) + 1 ≤
      (Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ) := by
    intro L
    rw [hratio L, le_div_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  refine ⟨pos, c, fun L => ⟨hW L, hInc L, hexp L, (hc L).1, (hc L).2.1, (hc L).2.2, hratio L⟩, ?_, ?_⟩
  · apply tendsto_atTop_mono hlow
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  · rintro ⟨κ, hκ, hev⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    set L := max N ⌈13 / κ⌉₊
    have h1 := hN L (le_max_left _ _)
    have h2 : ((c L).depth : ℝ) ≤ 13 := by exact_mod_cast (hc L).2.2
    have h3 := hlow L
    have h4 : (13 / κ : ℝ) ≤ L := by
      calc (13 / κ : ℝ) ≤ ⌈13 / κ⌉₊ := Nat.le_ceil _
        _ ≤ L := by exact_mod_cast le_max_right _ _
    have h5 : 13 < κ * ((L : ℝ) + 1) := by
      have : 13 / κ < (L : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hκ] at this
      linarith
    have h6 : κ * ((L : ℝ) + 1) ≤ κ * ((Fintype.card (AnnQ (L + 1)) : ℝ) /
        Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ)) := mul_le_mul_of_nonneg_left h3 hκ.le
    linarith
