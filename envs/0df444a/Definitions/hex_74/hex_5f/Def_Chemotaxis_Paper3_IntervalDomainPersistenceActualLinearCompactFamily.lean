-- Prove2me | Definitions.hex_74.hex_5f.Def_Chemotaxis_Paper3_IntervalDomainPersistenceActualLinearCompactFamily
-- name    : Chemotaxis_Paper3_IntervalDomainPersistenceActualLinearCompactFamily
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:13.489054+00:00
-- url     : https://prove2.me/theorems/745f952a-2661-55c3-81a2-34f1f3934890
-- title:
--   Time-Extended Profile Family for Spatial Minima
-- statement:
--   Let $\widetilde u(s,x)$ denote the spatial extension to $\mathbb R$ of the slice $u(s,\cdot)$ on $[0,1]$, and let $z(s)=\inf_{y\in[0,1]}u(s,y)$. The bundle defines a profile family $F$ and a companion time-derivative family $G$ for $s,x\in\mathbb R$.
--
--   $$
--   F(s,x)=\begin{cases}\widetilde u(s,x)&s>0,\\ z(s)&s\le0,\end{cases}\qquad G(s,x)=\begin{cases}\left.\dfrac{d}{dr}\widetilde u(r,x)\right|_{r=s}&s>0,\\0&s\le0.\end{cases}
--   $$
--
--   These families supply the profile and positive-time derivative data for the compact spatial minimum analysis.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceActualLinearCompactFamily.lean, lines 15-22, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e3.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceDiniCriterion
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
def intervalDomainActualLinearDanskinF
    (u : ℝ → intervalDomain.Point → ℝ) : ℝ → ℝ → ℝ :=
  fun s x => if 0 < s then intervalDomainLift (u s) x
    else intervalDomainSpatialMin u s
def intervalDomainActualLinearDanskinFt
    (u : ℝ → intervalDomain.Point → ℝ) : ℝ → ℝ → ℝ :=
  fun s x => if 0 < s then deriv (fun r => intervalDomainLift (u r) x) s else 0
end
end Chemotaxis.Paper3
end


