-- Prove2me | Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
-- name    : SoberonConvexBody_BallCompactness
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:57:43.239713+00:00
-- url     : https://prove2.me/theorems/88cdbc18-db52-5666-9e69-4c2b6e6a43eb
-- title:
--   Ball Compactness
-- statement:
--   Definitions and structural lemmas for Ball Compactness, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection
abbrev Param := (Fin 4 -> E4) × (Fin 4 -> Real)
def cfg (p : Param) : HyperplaneCfg := ⟨p.1,p.2⟩
def param (c : HyperplaneCfg) : Param := (c.normal,c.offset)
def deviation (p : Param) : Real :=
  (∑ i : Fin 4, |p.2 i|)+
    ∑ i : Fin 4, ∑ j : Fin 4, if i=j then 0 else |inner Real (p.1 i) (p.1 j)|
def lowResidual (p : Param) : Real :=
  ∑ I : Walsh4.Index, if I.Nonempty ∧ I.card ≤ 2 then |walsh ballMeasure (cfg p) I| else 0
def compactConfigs : Set Param :=
  (Set.univ.pi (fun _ : Fin 4 => Metric.sphere (0 : E4) 1)) ×ˢ
    (Set.univ.pi (fun _ : Fin 4 => Set.Icc (-2 : Real) 2))
def ballVolume : Real := ballMeasure.real Set.univ
end SoberonConvexBody.BallCompactness


