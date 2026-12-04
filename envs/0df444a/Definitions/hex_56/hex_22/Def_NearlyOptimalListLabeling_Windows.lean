-- Prove2me | Definitions.hex_56.hex_22.Def_NearlyOptimalListLabeling_Windows
-- name    : NearlyOptimalListLabeling_Windows
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T20:51:53.712369+00:00
-- url     : https://prove2.me/theorems/56227bfd-b2d8-5be7-b56f-39b32fea7506
-- title:
--   Dyadic rebuild windows and signed free-slot increments
-- statement:
--   Let $K=k_{\max}$. Scale $k>0$ has weight $2^{-(k+1)}(1+k/K)$ and scale zero takes the remaining mass. For a fixed local left/right stream, scale $k$ cuts it into windows of length $w_k=w_{\min}2^{K-k}$ with a possibly truncated last window. A right insertion contributes $+1$ to the skew and a left insertion contributes $-1$. The skew $D_j^k$ is the sum in window $j$. Odd-numbered windows have array skew zero, and even-numbered windows use $Q_j=mD_{j-1}^k/(\beta w_k)$.
--
--   With $F$ the final free fraction, $\sigma(v)\in\{-1,1\}$ the insertion direction, and $D$ the total insertion skew, the increment for $v$ in window $j$ is
--   $$
--   \Delta(v)=\frac{\sigma(v)\big(2(1-F)Q_j-D\big)}{m+2\sigma(v)Q_j}.
--   $$
--   The normalized increment $\Lambda$ instead uses denominator $m$. The stopped increment is $\Delta$ when the initial free fraction is at most $1/2$ and is zero otherwise. The moments average over the random scale and a uniform index in the fixed local stream.
--
--   **Formalization note.** The base width is a positive integer and the other widths are dyadic multiples of it. This makes window pairing exact after rounding. Zero-based odd indices are the paper's even-numbered windows. The displayed definition of $\Delta$ fixes both the window and the routing side, which refines the prose immediately after Lemma 8.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §§4–6, pp. 5–18. https://arxiv.org/pdf/2405.00807v1#page=6

import Definitions.hex_24.hex_45.Def_NearlyOptimalListLabeling_Problem

open scoped ENNReal

namespace NearlyOptimalListLabeling

noncomputable def positiveScaleMass (K k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 1) * (1 + (k : ℝ) / K)

noncomputable def scaleMass (K : ℕ) (k : Fin (K + 1)) : ℝ :=
  if k.val = 0 then 1 - ∑ i : Fin K, positiveScaleMass K (i.val + 1)
  else positiveScaleMass K k.val

private theorem geometric_sum (K : ℕ) :
    ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private theorem scaleMass_nonneg (K : ℕ) (k : Fin (K + 1)) : 0 ≤ scaleMass K k := by
  unfold scaleMass
  split
  · apply sub_nonneg.mpr
    calc
      ∑ i : Fin K, positiveScaleMass K (i.val + 1)
          ≤ ∑ i : Fin K, (1 / 2 : ℝ) ^ (i.val + 1) := by
        apply Finset.sum_le_sum
        intro i _
        unfold positiveScaleMass
        rw [pow_succ]
        have hK : (0 : ℝ) < K := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
        have hi : ((i.val + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast i.isLt
        have hdiv := (div_le_one hK).mpr hi
        have hpow : 0 ≤ (1 / 2 : ℝ) ^ (i.val + 1) := by positivity
        nlinarith
      _ = ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (i + 1) := by
        rw [Finset.sum_fin_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i hi
        simp [Finset.mem_range.mp hi]
      _ = 1 - (1 / 2 : ℝ) ^ K := geometric_sum K
      _ ≤ 1 := sub_le_self _ (by positivity)
  · unfold positiveScaleMass
    positivity

noncomputable def scaleLaw (K : ℕ) : PMF (Fin (K + 1)) :=
  PMF.ofFintype (fun k => ENNReal.ofReal (scaleMass K k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => scaleMass_nonneg K k),
      Fin.sum_univ_succ]
    simp [scaleMass])

/-- The shortest window has `base` updates. Larger scales are exact dyadic multiples. -/
def windowWidth (base K k : ℕ) : ℕ := base * 2 ^ (K - k)

/-- A fixed local insertion stream. A true direction denotes the right child. -/
structure WindowExperiment where
  capacity : ℕ
  initialCount : ℕ
  base : ℕ
  maxScale : ℕ
  beta : ℝ
  directions : List Bool

namespace WindowExperiment

def width (E : WindowExperiment) (k : ℕ) : ℕ :=
  windowWidth E.base E.maxScale k

def quota (E : WindowExperiment) : ℕ := E.width 0

noncomputable def effectiveAlpha (E : WindowExperiment) : ℝ :=
  (E.capacity : ℝ) / E.quota

def Fits (E : WindowExperiment) : Prop :=
  0 < E.capacity ∧ 0 < E.base ∧ 0 < E.maxScale ∧
    E.directions.length ≤ E.quota ∧ E.initialCount + E.directions.length ≤ E.capacity

noncomputable def initialFree (E : WindowExperiment) : ℝ :=
  1 - (E.initialCount : ℝ) / E.capacity

noncomputable def finalFree (E : WindowExperiment) : ℝ :=
  1 - (E.initialCount + E.directions.length : ℕ) / (E.capacity : ℝ)

def sign (right : Bool) : ℤ := if right then 1 else -1

def skewOf (directions : List Bool) : ℤ := (directions.map sign).sum

def window (E : WindowExperiment) (k j : ℕ) : List Bool :=
  (E.directions.drop (j * E.width k)).take (E.width k)

def insertionSkew (E : WindowExperiment) (k j : ℕ) : ℤ :=
  skewOf (E.window k j)

/-- With zero-based windows, index 0 is balanced and index 1 uses the skew from index 0. -/
noncomputable def arraySkew (E : WindowExperiment) (k j : ℕ) : ℝ :=
  if j % 2 = 1 then
    (E.capacity : ℝ) * E.insertionSkew k (j - 1) / (E.beta * E.width k)
  else 0

def windowCount (E : WindowExperiment) (k : ℕ) : ℕ :=
  (E.directions.length + E.width k - 1) / E.width k

noncomputable def squaredSkews (E : WindowExperiment) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (E.windowCount k), (E.insertionSkew k j : ℝ) ^ 2

noncomputable def pairedSkews (E : WindowExperiment) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (E.windowCount k),
    if j % 2 = 1 then (E.insertionSkew k (j - 1) : ℝ) * E.insertionSkew k j else 0

noncomputable def numerator (E : WindowExperiment) (k : ℕ)
    (v : Fin E.directions.length) : ℝ :=
  (sign (E.directions.get v) : ℝ) *
    (2 * (1 - E.finalFree) * E.arraySkew k (v.val / E.width k) - skewOf E.directions)

noncomputable def drift (E : WindowExperiment) (k : ℕ)
    (v : Fin E.directions.length) : ℝ :=
  E.numerator k v /
    ((E.capacity : ℝ) + 2 * sign (E.directions.get v) * E.arraySkew k (v.val / E.width k))

noncomputable def normalizedDrift (E : WindowExperiment) (k : ℕ)
    (v : Fin E.directions.length) : ℝ :=
  E.numerator k v / E.capacity

noncomputable def driftError (E : WindowExperiment) (k : ℕ)
    (v : Fin E.directions.length) : ℝ :=
  E.drift k v - E.normalizedDrift k v

noncomputable def stoppedDrift (E : WindowExperiment) (k : ℕ)
    (v : Fin E.directions.length) : ℝ :=
  if E.initialFree ≤ 1 / 2 then E.drift k v else 0

/-- First sample the scale, then independently choose one insertion uniformly. -/
noncomputable def moment (E : WindowExperiment)
    (f : Fin (E.maxScale + 1) → Fin E.directions.length → ℝ) : ℝ :=
  ∑ k, scaleMass E.maxScale k * ((∑ v, f k v) / E.directions.length)

end WindowExperiment

end NearlyOptimalListLabeling


