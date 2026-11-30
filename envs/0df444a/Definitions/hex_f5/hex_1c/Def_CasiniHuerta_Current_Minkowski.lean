-- Prove2me | Definitions.hex_f5.hex_1c.Def_CasiniHuerta_Current_Minkowski
-- name    : CasiniHuerta_Current_Minkowski
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:26:13.148255+00:00
-- url     : https://prove2.me/theorems/f51cc1ce-8f1c-4ec4-a4e5-ede8643cdf21
-- title:
--   Minkowski space $\mathbb R^{1,D-1}$, the future light cone and the Lorentz group
-- statement:
--   Space-time vectors are $s = (s^0, s^1,\dots,s^{D-1})\in\mathbb R^D$, index $0$ being time. The metric is $g = \operatorname{diag}(-1, 1, \dots, 1)$, the signature in which $(x-y)^2 > 0$ for space-like separated points, so
--   $$s\cdot t = -s^0t^0 + \sum_{i\ge1}s^it^i .$$
--
--   1. $s$ is **space-like** if $s\cdot s > 0$; its invariant length is $l = \sqrt{s\cdot s}$.
--   2. Indices are lowered with the metric, $\eta_\mu = g_{\mu\alpha}\eta^\alpha$.
--   3. The **(closed) future light cone** is $\{\eta : \eta^0\ge 0,\ \eta\cdot\eta\le0\}$, the "positive light cone" of Eq. (17).
--   4. A matrix $\Lambda$ is a **Lorentz transformation** if $\Lambda^{\mathsf T} g\Lambda = g$ (the group $O(1,D-1)$); it is **proper orthochronous** ($SO^+(1,D-1)$) if moreover $\det\Lambda = 1$ and $\Lambda^0{}_0 > 0$.
--
--   **Formalization Note** The time component is index `0 : Fin D`, which requires $D \ge 1$ (`NeZero D`); all theorems assume $D\ge2$.
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 4 (PDF 4), below Eq. (15) (metric signature); p. 5 (PDF 5), Eq. (17) (positive light cone)

import Mathlib

open Matrix

namespace CasiniHuerta.Current

/-- Diagonal entry of the Minkowski metric `g = diag(-1, +1, …, +1)` on `ℝ^D = ℝ^{1,D-1}`,
index `0` being time. The paper takes the signature with `(x - y)² > 0` for space-like separated
points, arXiv:0812.1773v2, p. 4 (PDF 4), below Eq. (15). -/
def metricSign {D : ℕ} (μ : Fin D) : ℝ := if μ.val = 0 then -1 else 1

/-- The Minkowski product `s · t = -s⁰ t⁰ + ∑_{i ≥ 1} sⁱ tⁱ` (mostly plus). -/
def minkowski {D : ℕ} (s t : Fin D → ℝ) : ℝ := ∑ μ, metricSign μ * s μ * t μ

/-- The metric tensor `g^{μν} = g_{μν} = diag(-1, 1, …, 1)`. -/
def metric {D : ℕ} (μ ν : Fin D) : ℝ := if μ = ν then metricSign μ else 0

/-- `s` is space-like: `s · s > 0` (arXiv:0812.1773v2, p. 4). -/
def IsSpacelike {D : ℕ} (s : Fin D → ℝ) : Prop := 0 < minkowski s s

/-- The invariant length `l = √((x - y)²)` of a space-like vector `s = x - y`. -/
noncomputable def lorentzLength {D : ℕ} (s : Fin D → ℝ) : ℝ := Real.sqrt (minkowski s s)

/-- Lowering an index: `η_μ = g_{μα} η^α`. -/
def lower {D : ℕ} (η : Fin D → ℝ) : Fin D → ℝ := fun μ => metricSign μ * η μ

/-- The closed future light cone ("positive light cone", arXiv:0812.1773v2, p. 5, Eq. (17)):
vectors with `η⁰ ≥ 0` and `η · η ≤ 0` (time-like or null, future directed, or zero). -/
def futureLightCone (D : ℕ) [NeZero D] : Set (Fin D → ℝ) :=
  {η | 0 ≤ η 0 ∧ minkowski η η ≤ 0}

/-- The metric as a matrix, `diag(-1, 1, …, 1)`. -/
def minkowskiMatrix (D : ℕ) : Matrix (Fin D) (Fin D) ℝ := Matrix.diagonal metricSign

/-- `Λ` is a Lorentz transformation: `Λᵀ g Λ = g` (the full Lorentz group `O(1, D-1)`). -/
def IsLorentz {D : ℕ} (Λ : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  Λᵀ * minkowskiMatrix D * Λ = minkowskiMatrix D

/-- `Λ` is a proper orthochronous Lorentz transformation (`SO⁺(1, D-1)`): Lorentz, `det Λ = 1`
and `Λ⁰₀ > 0`. -/
def IsProperOrthochronous {D : ℕ} [NeZero D] (Λ : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  IsLorentz Λ ∧ Λ.det = 1 ∧ 0 < Λ 0 0

end CasiniHuerta.Current


