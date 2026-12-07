-- Prove2me | Definitions.hex_9a.hex_76.Def_CamposSpherePacking_paperDiscretizationDegreeScale
-- name    : CamposSpherePacking_paperDiscretizationDegreeScale
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T19:36:38.185141+00:00
-- url     : https://prove2.me/theorems/9a76fffe-af19-5545-9187-b1397c9f4632
-- title:
--   Discretization degree scale of Lemma 2.1 ($\Delta = (\sqrt{d}/(4\log d))^d$)
-- statement:
--   For each natural number $d$, this function returns $\left(\sqrt{d}/(4\log d)\right)^{d}$ — the degree scale $\Delta$ of Lemma 2.1 of Campos–Jenssen–Michelen–Sahasrabudhe — with the base and exponent interpreted in the real numbers using Lean's real-power operation. Equivalently $\Delta = \left(d/(16(\log d)^2)\right)^{d/2}$. (Replaces `CamposSpherePacking_discretizationDegreeScale`, which mis-scaled the constant as $\left(d/(4\log d)\right)^{d/2}$; the old definition is deprecated.)
-- source:
--   M. Campos, M. Jenssen, M. Michelen, and J. Sahasrabudhe, "A new lower bound for sphere packing," arXiv:2312.10026, Lemma 2.1, https://arxiv.org/abs/2312.10026

import Mathlib

noncomputable section

namespace CamposSpherePacking

/-- The degree scale $\Delta = (\sqrt{d} / (4 \log d))^d$ of Lemma 2.1 of
Campos--Jenssen--Michelen--Sahasrabudhe, "A new lower bound for sphere
packing". The base is $\sqrt{d} / (4 \log d)$ raised to the full $d$-th power,
equivalently $(d / (16 (\log d)^2))^{d/2}$. -/
def paperDiscretizationDegreeScale (d : ℕ) : ℝ :=
  Real.rpow ((Real.sqrt (d : ℝ)) / (4 * Real.log (d : ℝ))) ((d : ℝ))

end CamposSpherePacking


