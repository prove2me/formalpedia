-- Prove2me | Definitions.hex_e3.hex_d9.Def_MinSumFPT_Gonz
-- name    : MinSumFPT_Gonz
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:13:43.465673+00:00
-- url     : https://prove2.me/theorems/e3d92e21-7b7f-5844-89bb-892b0b535dbd
-- title:
--   Farthest-first (Gonzalez) centers and radius
-- statement:
--   Farthest-first (Gonzalez) traversal for a finite (pseudo)metric $d$ on the points $\{0,\dots,n-1\}$.
--
--   Given a sequence of centers $c_0, c_1, \dots$ of points, write
--   $$
--   \mathrm{md}(t,p) = \min_{0 \le s \le t} d(p, c_s)
--   $$
--   for the distance from $p$ to the first $t+1$ centers. The sequence is **farthest-first up to $k$** ($\mathrm{FF}$) if for every $t<k$ the center $c_{t+1}$ maximizes $\mathrm{md}(t,\cdot)$, i.e. $\mathrm{md}(t,p) \le \mathrm{md}(t,c_{t+1})$ for all points $p$. The **Gonzalez radius** is
--   $$
--   r = \mathrm{md}(k-1, c_k) = \min_{s<k} d(c_k, c_s),
--   $$
--   and $M_0 = \{c_0,\dots,c_{k-1}\}$ is the set of the first $k$ centers.
--
--   These objects provide the crude initial solution used in place of a constant-factor $k$-median solution in Stage 1 of the min-sum clustering algorithm: $\sum_p d(p, M_0) \le n r$, while every clustering into $k$ clusters costs at least $2r$.
-- source:
--   Karthik C. S.–Lee–Rabani–Schwiegelshohn–Zhou, A Fixed Parameter Sublinear Time Approximation Scheme for Metric Min-Sum Clustering, arXiv:2610.15148, §2.3 (Stage 1 needs an initial set M with sum_p d(p,m_p) ≤ c·OPT, c ≤ n²); Gonzalez (1985) farthest-first traversal

import Mathlib

namespace MinSumFPT.Gonz

open Finset

/-- `md d c t p = min_{s ≤ t} d(p, c s)`: distance from `p` to the first `t+1` centers. -/
noncomputable def md {n : ℕ} (d : Fin n → Fin n → ℝ) (c : ℕ → Fin n) (t : ℕ) (p : Fin n) : ℝ :=
  (range (t+1)).inf' ⟨0, by simp⟩ (fun s => d p (c s))

/-- Farthest-first (Gonzalez) property of the center sequence `c 0, …, c k`: each `c (t+1)`
maximizes the distance to `{c 0, …, c t}`. -/
def FF {n : ℕ} (d : Fin n → Fin n → ℝ) (c : ℕ → Fin n) (k : ℕ) : Prop :=
  ∀ t < k, ∀ p, md d c t p ≤ md d c t (c (t+1))

/-- The Gonzalez radius `r = min_{s < k} d(c k, c s)`. -/
noncomputable def rad {n : ℕ} (d : Fin n → Fin n → ℝ) (c : ℕ → Fin n) (k : ℕ) : ℝ :=
  md d c (k-1) (c k)

/-- The first `k` centers `{c 0, …, c (k−1)}` as a finset. -/
def cset {n : ℕ} (c : ℕ → Fin n) (k : ℕ) : Finset (Fin n) := (range k).image c

lemma cset_nonempty {n : ℕ} (c : ℕ → Fin n) {k : ℕ} (hk : 1 ≤ k) : (cset c k).Nonempty :=
  ⟨c 0, mem_image.2 ⟨0, by simp; omega, rfl⟩⟩

end MinSumFPT.Gonz


