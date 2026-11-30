-- Prove2me | Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
-- name    : SoberonConvexBody_GeometryCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:41:59.911527+00:00
-- url     : https://prove2.me/theorems/5539ed68-c2b7-5710-92bf-44a486889ede
-- title:
--   Geometry Core
-- statement:
--   Definitions and structural lemmas for Geometry Core, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E5 := EuclideanSpace ℝ (Fin 5)
abbrev HyperplaneCfg := Cells.HyperplaneCfg
def UnitCfg (c : HyperplaneCfg) : Prop := ∀ i, ‖c.normal i‖ = 1
def walsh (μ : Measure E4) (c : HyperplaneCfg) (I : Walsh4.Index) : ℝ :=
  ∫ x, Cells.signCharacter c I x ∂μ
def angularPerturbation (tau : ℝ) (u : E4) : ℝ :=
  Tensors.A tau u u u + Tensors.B u u u u
def direction (x : E4) : E4 := (‖x‖)⁻¹ • x
def radialSet (tau eps : ℝ) : Set E4 :=
  {x | ‖x‖ ^ 4 ≤ 1 + eps * angularPerturbation tau (direction x)}
def radialMeasure (tau eps : ℝ) : Measure E4 :=
  volume.restrict (radialSet tau eps)
def supportBody (tau eps : ℝ) : Set E4 :=
  {x | ∀ u : E4, ‖u‖ = 1 →
    inner ℝ x u ≤ 1 + (eps / 4) * angularPerturbation tau u}
def supportMeasure (tau eps : ℝ) : Measure E4 :=
  volume.restrict (supportBody tau eps)
def linearRadialSet (tau eps : ℝ) : Set E4 :=
  {x | ‖x‖ ≤ 1 + (eps / 4) * angularPerturbation tau (direction x)}
def shrunkenLinearRadialSet (tau eps D : ℝ) : Set E4 :=
  {x | ‖x‖ ≤
    1 + (eps / 4) * angularPerturbation tau (direction x) - D * eps^2}
def highWalsh (μ : Measure E4) (c : HyperplaneCfg) : E5 :=
  WithLp.toLp 2 ![walsh μ c {1,2,3},
    walsh μ c {0,2,3},
    walsh μ c {0,1,3},
    walsh μ c {0,1,2},
    walsh μ c {0,1,2,3}]
def highScale : Fin 5 -> Real :=
  ![(3 / 2 : Real) * SphereGeometry.coordinateMoment {1,2,3},
    (3 / 2 : Real) * SphereGeometry.coordinateMoment {0,2,3},
    (3 / 2 : Real) * SphereGeometry.coordinateMoment {0,1,3},
    (3 / 2 : Real) * SphereGeometry.coordinateMoment {0,1,2},
    6 * SphereGeometry.coordinateMoment {0,1,2,3}]
def scaledObstruction (tau : Real) (q : Fin 4 -> E4) : E5 :=
  WithLp.toLp 2 (fun i => highScale i * Tensors.obstruction tau q i)
noncomputable def fourthRoot (a : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt a)
end SoberonConvexBody


