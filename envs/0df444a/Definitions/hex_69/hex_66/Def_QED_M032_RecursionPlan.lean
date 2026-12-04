-- Prove2me | Definitions.hex_69.hex_66.Def_QED_M032_RecursionPlan
-- name    : QED_M032_RecursionPlan
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-03T23:38:03.235016+00:00
-- url     : https://prove2.me/theorems/6966b365-2641-5ec4-a1d3-4f788c28ae11
-- title:
--   QED-M032: good-set and tiling data of the recursion phase
-- statement:
--   **Good-set and tiling data of the recursion phase of the padded pruned five-term recursion.**
--
--   The recursion phase of the arithmetic core of Theorem 5.1 of Tomar, *Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?* (Version 4, 27 October 2026, hexagon:2611.00388v1), Section 5, pp. 14--16, starts from the setup encoding `e` of `QEDIsSetup`: the banded layout of the instance followed by the word encodings of the two fixed $\mathbb F_2$-linear re-indexing maps $\Gamma$ and $\Delta$ of Majdoddin, arXiv:2610.17420, Section 4.  Before it can run the recursion it has to select the good sets of $m$ levels that re-index the squared run, and it has to build the tiling of the output and locate the requested entries.  These are the two tasks whose cost the setup profile `setupOps` records.
--
--   This definition records the split of `setupOps` into the two shares that belong to these tasks:
--   $$
--   \mathrm{goodSetOps}(c,N,D)=N L^4,\qquad
--   \mathrm{tileOps}(c,N,D,|W|)=\frac{L N^2}{N_0^2}+L^2|W|,
--   $$
--   so that `setupOps = goodSetOps + tileOps`.  It also records the input of the recursion proper.  `QEDIsRecInput c x e e'` says that $e'$ is $e$ followed by the encodings of a list $gs$ of exactly `goodSetCount c D` good sets of levels: each member of $gs$ has cardinality $m=\mathrm{padLevel}(D)$, the columns of $\Gamma$ at it and the columns of $\Delta$ at its complement are both bases (equivalently, the subset sums of the columns are pairwise distinct), and each set is encoded as the indicator row of its levels, so it takes $L$ words.  In the degenerate case $D=1$, where `QEDIsSetup` may give the banded layout alone, the recursion input is just $e'=e$.  The function `planSlack c = 6⌈c⌉+6` is the fixed exponent by which appending these encodings can grow the length of the input.
--
--   The two children `..._recursion_goodsets` and `..._recursion_kernel` of `thin_prod_offline_algorithm_recursion_padded_core_recursion` are the good-set phase and the band encodings together with the pruned recursion; their budgets are the two shares `goodSetOps` and `4 * leafOps + encodingOps + tileOps`.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16: the good-set phase of the pruned five-term recursion, the tiling of the output and the input of the recursion proper; building on Majdoddin, arXiv:2610.17420, Sections 4-6 and Lemma 4.1.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion
import Definitions.hex_7d.hex_f9.Def_QED_M032_Padding
import Definitions.hex_82.hex_13.Def_QED_M032_Banded
import Definitions.hex_55.hex_2e.Def_QED_M032_Setup

/-!
# QED-M032: the good-set and tiling data of the recursion phase

The recursion phase of the arithmetic core of the pruned five-term recursion starts from the
setup encoding `e` of `QEDIsSetup`: the banded layout of the instance followed by the word
encodings of the two re-indexing maps `Γ` and `Delta`.  Before it can run the recursion it has to

* select a full list of good sets of levels from the re-indexing maps (the search whose cost the
  first term `N L⁴` of `setupOps` bounds), and
* build the tiling of the output and locate the requested entries (the remaining terms
  `L N²/N₀² + L² |W|` of `setupOps`).

This file records the split of `setupOps` into these two shares and the input of the recursion
proper: the setup encoding with the encodings of a full list of good sets appended.  The two
children `..._recursion_goodsets` and `..._recursion_kernel` of
`thin_prod_offline_algorithm_recursion_padded_core_recursion` are the good-set search and the
band encodings together with the pruned recursion; their budgets are `goodSetOps` and
`4 * leafOps + encodingOps + tileOps`, which add up to the budget of the parent.
-/

namespace OpenProblems.QEDM032

noncomputable section

/-- The share of `setupOps` spent on the re-indexing maps and on finding the good sets: the
first term `N L⁴` of `setupOps`. -/
def goodSetOps (c : ℝ) (N D : ℕ) : ℝ :=
  (N : ℝ) * (levelCount c D : ℝ) ^ 4

/-- The share of `setupOps` spent on the tiling and on locating the output entries: the
remaining terms `L N²/N₀² + L² |W|` of `setupOps`. -/
def tileOps (c : ℝ) (N D pairs : ℕ) : ℝ :=
  (levelCount c D : ℝ) * (N : ℝ) ^ 2 / (blockSize c D : ℝ) ^ 2 +
    (levelCount c D : ℝ) ^ 2 * (pairs : ℝ)

/-- The two shares add up to the setup profile. -/
theorem setupOps_eq_goodSetOps_add_tileOps (c : ℝ) (N D pairs : ℕ) :
    setupOps c N D pairs = goodSetOps c N D + tileOps c N D pairs := by
  unfold setupOps goodSetOps tileOps
  ring_nf

/-- The fixed exponent by which the recursion input can grow over the setup encoding when the
encodings of `goodSetCount` sets of levels are appended. -/
def planSlack (c : ℝ) : ℕ := 6 * Nat.ceil c + 6

/-- The indicator vector of a set of levels, as a one-row matrix over `F₂`. -/
def qedIndMat {L : ℕ} (Q : Finset (Fin L)) : Fin 1 → Fin L → QEDF2 :=
  fun _ ℓ => if ℓ ∈ Q then (1 : QEDF2) else 0

/-- The word encoding of a list of sets of levels: one indicator row of length `L` per set. -/
def qedEncSets {L : ℕ} (gs : List (Finset (Fin L))) : List ℕ :=
  gs.flatMap (fun Q => qedEncMat (qedIndMat Q))

/-- The encoding of a list of sets of levels has `L` words per set. -/
theorem qedEncSets_length {L : ℕ} (gs : List (Finset (Fin L))) :
    (qedEncSets gs).length = gs.length * L := by
  induction gs with
  | nil => simp [qedEncSets]
  | cons Q gs ih =>
      have h : (qedEncSets (Q :: gs)).length = L + (qedEncSets gs).length := by
        simp [qedEncSets, qedEncMat_length]
      rw [h, ih, List.length_cons]
      ring

/-- The recursion input: the setup encoding `e` together with the encodings of a full list of
good sets of levels, `e' = e ++ qedEncSets gs`.  In the degenerate case `D = 1` the setup
encoding may be the banded layout alone, and then `e' = e`.  The list `gs` has exactly
`goodSetCount c D` members, all of cardinality `m = padLevel D`, and the columns of `Γ` at a
member and the columns of `Delta` at its complement are both bases. -/
def QEDIsRecInput {ε : ℝ} {K : ℕ} (c : ℝ) (x : PadInst ε K) (e e' : List ℕ) : Prop :=
  (∃ (Γ : Fin (padLevel x.D) → Fin (levelCount c x.D) → QEDF2)
     (Delta : Fin (levelCount c x.D - padLevel x.D) → Fin (levelCount c x.D) → QEDF2)
     (gs : List (Finset (Fin (levelCount c x.D)))),
      e = bandedEnc x ++ qedEncMat Γ ++ qedEncMat Delta ∧
      e' = e ++ qedEncSets gs ∧
      gs.length = goodSetCount c x.D ∧
      (∀ Q ∈ gs, Q.card = padLevel x.D ∧ qedGoodAt Γ Q ∧
        qedGoodAt Delta (Finset.univ \ Q))) ∨
    (x.D = 1 ∧ e = bandedEnc x ∧ e' = e)

/-- A recursion input extends the setup encoding by `goodSetCount` sets of `L` levels. -/
theorem QEDIsRecInput.length_le {ε : ℝ} {K : ℕ} {c : ℝ} {x : PadInst ε K} {e e' : List ℕ}
    (h : QEDIsRecInput c x e e') :
    e'.length ≤ e.length + goodSetCount c x.D * levelCount c x.D := by
  rcases h with ⟨Γ, Delta, gs, rfl, rfl, hlen, _⟩ | ⟨_, rfl, rfl⟩
  · rw [List.length_append, qedEncSets_length, hlen]
  · simp

end

end OpenProblems.QEDM032


