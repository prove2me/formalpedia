-- Prove2me | Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
-- name    : RGGThreshold_routeB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T06:39:43.282538+00:00
-- url     : https://prove2.me/theorems/1ee633bb-40d1-510c-91bd-fa106e39b4b9
-- title:
--   Route-B objects: weak pseudorandom class, hmBcrepresentation of (n,d,p)$, event $ on coordinates, exponent (H)$
-- statement:
--   Auxiliary objects for a spectral-free proof of Theorem 1.2 of Hunter–Milojević–Sudakov.
--
--   1. **Weak pseudorandom class** $\mathcal E_w(K)$: a graph $H$ on $[n]$ with centred adjacency $A_{ij}-p$ belongs to it when conditions (i), (ii) and (iv) of Definition 2.2 hold with constant $K$ (row sums $\sum_i |A_{s_1 i}-p|\le Kpn$, co-degree sums $\sum_i|A_{s_1i}-p||A_{s_2i}-p|\le Kp^2n$, tail-interval signed sums $|\sum_{i\ge s}(A_{s_1i}-p)|\le K\sqrt{pn\log n}$ and $|\sum_{i\ge s}(A_{s_1i}-p)(A_{s_2i}-p)|\le K\sqrt{p^2n\log n}$, and absolute triangle sums $\le Kp^3n^2$). The spectral condition (iii) is omitted.
--
--   2. **Sphere marginal** $\sigma_m$: the law of the first coordinate of a uniform point of $S^{m-1}\subset\mathbb R^m$.
--
--   3. **The $t$-array**: independent reals $t_{ik}$, $0\le k<i<n$, with $t_{ik}\sim\sigma_{d-k}$ (and $t_{ik}=0$ otherwise). From them the lower-triangular coordinate matrix
--   $$W_{ik}=t_{ik}\prod_{l<k}\sqrt{1-t_{il}^2}\ (k<i),\qquad W_{ii}=\prod_{l<i}\sqrt{1-t_{il}^2},$$
--   whose rows play the role of the Gram–Schmidt coordinates $v_i$ of Lemma 4.9; the graph $G_\tau(t)$ joins $i\ne j$ when $\langle W_i,W_j\rangle\ge\tau$.
--
--   4. **Event $F$** (Definition 2.4) evaluated on $W$, and the exponent
--   $$f(H)=\frac{\kappa_\triangle N_\triangle(H)}{\sqrt d}+\frac{\kappa_\square N_\square(H)}{d}+\frac{\kappa_\diamond N_\diamond(H)}{d}$$
--   of Proposition 2.1.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Definitions 2.2, 2.4, Lemma 4.9, Proposition 2.1

import Mathlib
import Definitions.hex_7c.hex_45.Def_RGGThreshold_eventF
import Definitions.hex_f7.hex_0b.Def_RGGThreshold_signedTri
import Definitions.hex_1a.hex_b3.Def_RGGThreshold_kappaTri
import Definitions.hex_0f.hex_b8.Def_RGGThreshold_sphCDF

open MeasureTheory

namespace RGGThreshold

/-- The weak pseudorandom class `𝓔_w`: Definition 2.2 of Hunter–Milojević–Sudakov
(arXiv:2607.22480) without the spectral condition (iii). -/
def InEw (K : ℝ) (n : ℕ) (p : ℝ) (H : SimpleGraph (Fin n)) : Prop :=
  (∀ s₁ : Fin n, ∑ i, |centredAdj p H s₁ i| ≤ K * p * n) ∧
  (∀ s₁ s₂ : Fin n, s₁ ≠ s₂ →
    ∑ i, |centredAdj p H s₁ i| * |centredAdj p H s₂ i| ≤ K * p ^ 2 * n) ∧
  (∀ s : ℕ, s < n → ∀ s₁ : Fin n,
    |∑ i ∈ tailSet n s, centredAdj p H s₁ i| ≤ K * Real.sqrt (p * n * Real.log n)) ∧
  (∀ s : ℕ, s < n → ∀ s₁ s₂ : Fin n, s₁ ≠ s₂ →
    |∑ i ∈ tailSet n s, centredAdj p H s₁ i * centredAdj p H s₂ i| ≤
      K * Real.sqrt (p ^ 2 * n * Real.log n)) ∧
  (∀ s : Fin n, ∑ i, ∑ j,
    (if s < i ∧ i < j then |centredAdj p H s i * centredAdj p H s j * centredAdj p H i j| else 0)
      ≤ K * p ^ 3 * n ^ 2)

/-- The law of the first coordinate of a uniform point of `S^{m-1} ⊂ ℝ^m`. -/
noncomputable def sphMarg (m : ℕ) : Measure ℝ :=
  (RGGDetect.unifSphere m).map firstCoord

instance sphMarg.instIsFiniteMeasure (m : ℕ) : IsFiniteMeasure (sphMarg m) := by
  unfold sphMarg; infer_instance

/-- Law of the entry `t i k`: `sphMarg (d - k)` below the diagonal (`k < i`), `δ₀` elsewhere. -/
noncomputable def tComp (n d : ℕ) (i k : Fin n) : Measure ℝ :=
  if k < i then sphMarg (d - k.val) else Measure.dirac 0

instance tComp.instIsFiniteMeasure (n d : ℕ) (i k : Fin n) : IsFiniteMeasure (tComp n d i k) := by
  unfold tComp; split_ifs <;> infer_instance

/-- The law of the array `t = (t i k)`: independent entries, `t i k ∼ sphMarg (d - k)` for `k < i`. -/
noncomputable def tLaw (n d : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi fun i : Fin n => Measure.pi fun k : Fin n => tComp n d i k

/-- The coordinate matrix built from `t`: `W i k = t i k ∏_{l<k} √(1 - t i l²)` for `k < i`,
`W i i = ∏_{l<i} √(1 - t i l²)`, and `0` above the diagonal. -/
noncomputable def tW {n : ℕ} (t : Fin n → Fin n → ℝ) (i k : Fin n) : ℝ :=
  if k < i then t i k * ∏ l : Fin n, (if l < k then Real.sqrt (1 - t i l ^ 2) else 1)
  else if k = i then ∏ l : Fin n, (if l < i then Real.sqrt (1 - t i l ^ 2) else 1)
  else 0

/-- The geometric graph of the rows of `tW t`: `i ~ j` iff `i ≠ j` and `τ ≤ ⟨W_i, W_j⟩`. -/
def tGraph {n : ℕ} (τ : ℝ) (t : Fin n → Fin n → ℝ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ τ ≤ ∑ k, tW t i k * tW t j k
  symm := ⟨fun i j h => ⟨h.1.symm, by
    have : ∑ k, tW t j k * tW t i k = ∑ k, tW t i k * tW t j k :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [this]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- The vector event `F` (Definition 2.4) on the coordinate matrix `tW t`. -/
def eventFt (n d : ℕ) : Set (Fin n → Fin n → ℝ) :=
  {t | ∀ s : ℕ, 1 ≤ s → s ≤ n → truncW d s (tW t) ∧ projW d s (tW t)}

/-- The exponent `f(H) = κ_△ N_△/√d + κ_□ N_□/d + κ_◇ N_◇/d` of Proposition 2.1. -/
noncomputable def fH {n : ℕ} (d : ℕ) (p : ℝ) (H : SimpleGraph (Fin n)) : ℝ :=
  kappaTri p * signedTri p H Finset.univ / Real.sqrt d +
    kappaC4 p * signedC4 p H Finset.univ / d + kappaDia p * signedDia p H Finset.univ / d

end RGGThreshold


