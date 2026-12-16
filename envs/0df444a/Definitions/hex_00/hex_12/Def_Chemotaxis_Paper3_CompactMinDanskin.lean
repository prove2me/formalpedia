-- Prove2me | Definitions.hex_00.hex_12.Def_Chemotaxis_Paper3_CompactMinDanskin
-- name    : Chemotaxis_Paper3_CompactMinDanskin
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:33.400135+00:00
-- url     : https://prove2.me/theorems/00123709-cbad-59ed-af44-06262f5f54bb
-- title:
--   Lower right Dini derivatives of compact minima
-- statement:
--   For a real function $z$, the lower right Dini derivative at $t$ is
--   $$
--   D_+^-z(t)=\liminf_{h\downarrow0}\frac{z(t+h)-z(t)}{h}.
--   $$
--   For a compact spatial set $K\subset\mathbb R$, the minimum family condition requires $z(s)\le f(s,x)$ for every $s\in\mathbb R$ and $x\in K$, and for every $s\in\mathbb R$ it requires some $x\in K$ with $f(s,x)=z(s)$. Each of the two uniform right-time conditions independently requires that for every $\varepsilon>0$ there exist $\eta>0$ such that for every $0<h<\eta$ and every $x\in K$ the respective inequality holds
--   $$
--   \frac{f(t+h,x)-f(t,x)}{h}\ge g(t,x)-\varepsilon,
--   \qquad
--   |f(t+h,x)-f(t,x)|\le\varepsilon.
--   $$
--   Here $g$ is the prescribed profile for the lower bound on the difference quotients.
--
--   These definitions identify the attained spatial minimum whose right-time variation is to be measured and specify the uniform estimates on the underlying family.
-- source:
--   Chemotaxis/Paper3/CompactMinDanskin.lean, lines 9-37, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology
namespace Chemotaxis.Paper3
noncomputable section
def compactMinLowerRightDini (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  Filter.liminf (fun h : ℝ => (z (t + h) - z t) / h) (𝓝[>] (0 : ℝ))
structure CompactMinFamily
    (K : Set ℝ) (f : ℝ → ℝ → ℝ) (z : ℝ → ℝ) : Prop where
  z_le : ∀ s x, x ∈ K → z s ≤ f s x
  exists_min : ∀ s, ∃ x, x ∈ K ∧ f s x = z s
def UniformRightDerivLowerOnCompact
    (K : Set ℝ) (f ft : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ eps > 0, ∃ eta > 0, ∀ h, 0 < h → h < eta →
    ∀ x, x ∈ K → ft t x - eps ≤ (f (t + h) x - f t x) / h
def UniformTimeContinuityOnCompact
    (K : Set ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ eps > 0, ∃ eta > 0, ∀ h, 0 < h → h < eta →
    ∀ x, x ∈ K → |f (t + h) x - f t x| ≤ eps
end
end Chemotaxis.Paper3
end


