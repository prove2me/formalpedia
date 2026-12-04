-- Prove2me | Definitions.hex_55.hex_2e.Def_QED_M032_Setup
-- name    : QED_M032_Setup
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-03T22:54:11.787466+00:00
-- url     : https://prove2.me/theorems/552e9aa4-663c-5335-92ac-fc9aa48062a0
-- title:
--   QED-M032: re-indexing maps and good sets of the pruned recursion
-- statement:
--   **The re-indexing maps and good sets of the pruned five-term recursion.**
--
--   The pruned five-term recursion of Theorem 5.1 of Tomar, *Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?* (Version 4, 27 October 2026, hexagon:2611.00388v1), Section 5, pp. 14--16, reads the indices of the strings of a squared run through two fixed $\mathbb F_2$-linear maps $\Gamma$ and $\Delta$ (Majdoddin, arXiv:2610.17420, Section 4).  Let $m=\mathrm{padLevel}(D)$ be the padded depth and $L=\mathrm{levelCount}(c,D)=\lceil c\,m\rceil$ the number of levels of the recursion, so that $L-m$ is the number of levels of the complementary map.  Then
--
--   * `QEDF2` is $\mathbb Z/2$, the field of the re-indexing maps;
--   * `qedSumMap Γ T` is the subset sum $\sum_{\ell\in T}\Gamma_{i,\ell}$ of the columns of $\Gamma$ at the levels of $T$, as a vector in $\mathbb F_2^m$;
--   * `qedGoodAt Γ Q` says that the subset sums of the columns of $\Gamma$ at the levels of $Q$ are pairwise distinct.  When $|Q|=m$ this is the statement that the columns of $\Gamma$ at $Q$ form a basis of $\mathbb F_2^m$: the $2^m$ subset sums are $2^m$ distinct vectors, so every index in $\mathbb F_2^m$ is read exactly once;
--   * `qedGoodSets Γ Delta` is the finite set of all sets $Q$ of $m$ levels such that the columns of $\Gamma$ at $Q$ form a basis and the columns of $\Delta$ at the complement of $Q$ form a basis;
--   * `qedEncMat Γ` is the word encoding of a matrix: its entries in row-major order, one word per entry;
--   * `QEDIsSetup c x e` says that the list $e$ is the setup data of the arithmetic core for the padded instance $x$: either $x$ has depth $D=1$ and $e$ is the banded layout `bandedEnc x`, or $e$ is `bandedEnc x` followed by the encodings of two re-indexing maps $\Gamma:\mathbb F_2^{m\times L}$ and $\Delta:\mathbb F_2^{(L-m)\times L}$ that have at least `goodSetCount c x.D` good sets.
--
--   The two children `thin_prod_offline_algorithm_recursion_padded_core_setup` and `thin_prod_offline_algorithm_recursion_padded_core_recursion` of the target `thin_prod_offline_algorithm_recursion_padded_core` are the setup phase that finds the maps and the recursion phase that consumes them.
--
--   **Formalization Note** The good-set condition is stated as injectivity of the subset-sum map rather than as linear independence of columns; for $|Q|=m$ over $\mathbb F_2$ the two are equivalent, and injectivity is the property the recursion actually uses.  `qedEncMat_length` records that the encoding of an $r\times c$ matrix has exactly $r\cdot c$ words, so the setup encoding extends the banded layout by at most $L^2$ words.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16: the re-indexing maps of the pruned five-term recursion and the good sets of levels on which every index of a squared run is read exactly once; building on Majdoddin, arXiv:2610.17420, Sections 3-6 and Lemma 4.1.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion
import Definitions.hex_7d.hex_f9.Def_QED_M032_Padding
import Definitions.hex_82.hex_13.Def_QED_M032_Banded

/-!
# QED-M032: the re-indexing maps and good sets of the pruned recursion

The pruned five-term recursion of Theorem 5.1 of Tomar, *Which Fine-Grained Lower Bounds Survive
the Refutation of 3SUM and APSP?* (Version 4, 27 October 2026, hexagon:2611.00388v1), Section 5,
pp. 14--16, reads the indices of the strings of a squared run through two fixed `F₂`-linear maps
`Γ` and `Delta` (Majdoddin, arXiv:2610.17420, Section 4).  A set `Q` of `m` levels is *good* when the
columns of `Γ` at `Q` and the columns of `Delta` at the complement of `Q` are both bases; on a good
set, the subset sums of the columns are all distinct, so every index is read exactly once.

This file records the data that the arithmetic core of the recursion receives from its setup
phase:

* `QEDF2` is `ZMod 2`, the field of the re-indexing maps;
* `qedSumMap Γ T` is the subset sum of the columns of `Γ` at `T`;
* `qedGoodAt Γ Q` says that the subset sums of the columns of `Γ` at `Q` are pairwise distinct,
  which for `|Q| = m` is the same as the columns at `Q` forming a basis of `F₂^m`;
* `qedGoodSets Γ Delta` is the finite set of all good sets `Q` of size `m`;
* `qedEncMat Γ` is the word encoding of a matrix (one word per entry);
* `QEDIsSetup c x e` says that `e` is the encoding of the instance `x` followed by the encodings of
  two re-indexing maps with at least `goodSetCount c x.D` good sets (and, in the degenerate case
  `D = 1`, that `e` is just the banded layout).

The two children `thin_prod_offline_algorithm_recursion_padded_core_setup` and
`thin_prod_offline_algorithm_recursion_padded_core_recursion` of the target
`thin_prod_offline_algorithm_recursion_padded_core` are the setup phase that finds the maps and
the recursion phase that consumes them.
-/

namespace OpenProblems.QEDM032

noncomputable section

/-- The field `F₂` of the re-indexing maps. -/
abbrev QEDF2 : Type := ZMod 2

/-- The subset sum of the columns of `Γ` at the levels of `T`: the `i`-th coordinate is the sum
over `ℓ ∈ T` of `Γ i ℓ`. -/
def qedSumMap {m L : ℕ} (Γ : Fin m → Fin L → QEDF2) (T : Finset (Fin L)) : Fin m → QEDF2 :=
  fun i => ∑ ℓ ∈ T, Γ i ℓ

/-- The subset sums of the columns of `Γ` at the levels of `Q` are pairwise distinct.  For
`|Q| = m` this is the statement that the columns of `Γ` at `Q` form a basis of `F₂^m`: the
`2^m` subset sums are `2^m` distinct vectors. -/
def qedGoodAt {m L : ℕ} (Γ : Fin m → Fin L → QEDF2) (Q : Finset (Fin L)) : Prop :=
  ∀ T1, T1 ⊆ Q → ∀ T2, T2 ⊆ Q → qedSumMap Γ T1 = qedSumMap Γ T2 → T1 = T2

/-- The good sets of a pair of re-indexing maps `Γ : F₂^{m × L}` and `Delta : F₂^{(L-m) × L}`: the
sets `Q` of `m` levels at which the columns of `Γ` are independent and the columns of `Delta` at the
complement of `Q` are independent. -/
def qedGoodSets {m L : ℕ} (Γ : Fin m → Fin L → QEDF2) (Delta : Fin (L - m) → Fin L → QEDF2) :
    Finset (Finset (Fin L)) := by
  classical
  exact Finset.univ.filter (fun Q => Q.card = m ∧ qedGoodAt Γ Q ∧
    qedGoodAt Delta (Finset.univ \ Q))

/-- The word encoding of a matrix: the entries in row-major order, one word per entry. -/
def qedEncMat {r c : ℕ} (Γ : Fin r → Fin c → QEDF2) : List ℕ :=
  (List.finRange r).flatMap (fun i => (List.finRange c).map (fun j => (Γ i j).val))

/-- The length of the encoding of a matrix. -/
theorem qedEncMat_length {r c : ℕ} (Γ : Fin r → Fin c → QEDF2) :
    (qedEncMat Γ).length = r * c := by
  simp [qedEncMat, List.length_flatMap, List.length_map, List.length_finRange]

/-- The setup data of the arithmetic core: the banded layout of the instance followed by the
encodings of two re-indexing maps that have at least `goodSetCount c x.D` good sets.  In the
degenerate case `D = 1` the setup is just the banded layout. -/
def QEDIsSetup {ε : ℝ} {K : ℕ} (c : ℝ) (x : PadInst ε K) (e : List ℕ) : Prop :=
  (x.D = 1 ∧ e = bandedEnc x) ∨
    ∃ (Γ : Fin (padLevel x.D) → Fin (levelCount c x.D) → QEDF2)
      (Delta : Fin (levelCount c x.D - padLevel x.D) → Fin (levelCount c x.D) → QEDF2),
      e = bandedEnc x ++ qedEncMat Γ ++ qedEncMat Delta ∧
        goodSetCount c x.D ≤ (qedGoodSets Γ Delta).card

/-- The setup encoding extends the banded layout by at most `L²` words, where `L` is the level
count. -/
theorem QEDIsSetup.length_le {ε : ℝ} {K : ℕ} {c : ℝ} {x : PadInst ε K} {e : List ℕ}
    (hc : 1 < c) (h : QEDIsSetup c x e) :
    e.length ≤ (bandedEnc x).length + (levelCount c x.D) ^ 2 := by
  rcases h with ⟨hD, rfl⟩ | ⟨Γ, Delta, rfl, _⟩
  · simp
  · rw [List.length_append, List.length_append, qedEncMat_length, qedEncMat_length,
      bandedEnc_length]
    have hLm : padLevel x.D ≤ levelCount c x.D := by
      unfold levelCount
      have hc' : (1 : ℝ) ≤ c := le_of_lt hc
      have hm : (0 : ℝ) ≤ (padLevel x.D : ℝ) := Nat.cast_nonneg _
      have h1 : (padLevel x.D : ℝ) ≤ c * (padLevel x.D : ℝ) := by nlinarith
      have h2 : (padLevel x.D : ℝ) ≤ (⌈c * (padLevel x.D : ℝ)⌉₊ : ℝ) :=
        le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    have heq : padLevel x.D * levelCount c x.D +
        (levelCount c x.D - padLevel x.D) * levelCount c x.D = levelCount c x.D ^ 2 := by
      have h1 : levelCount c x.D - padLevel x.D + padLevel x.D = levelCount c x.D :=
        Nat.sub_add_cancel hLm
      calc padLevel x.D * levelCount c x.D +
            (levelCount c x.D - padLevel x.D) * levelCount c x.D
          = ((levelCount c x.D - padLevel x.D) + padLevel x.D) * levelCount c x.D := by ring
        _ = levelCount c x.D * levelCount c x.D := by rw [h1]
        _ = levelCount c x.D ^ 2 := by ring
    omega

end

end OpenProblems.QEDM032


