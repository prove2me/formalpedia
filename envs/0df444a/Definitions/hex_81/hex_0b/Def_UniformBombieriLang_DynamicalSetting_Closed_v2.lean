-- Prove2me | Definitions.hex_81.hex_0b.Def_UniformBombieriLang_DynamicalSetting_Closed_v2
-- name    : UniformBombieriLang_DynamicalSetting_Closed_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:23.522478+00:00
-- url     : https://prove2.me/theorems/810b52a5-614e-53b8-ad72-572d5bb45800
-- title:
--   Zariski closed subset of a set
-- statement:
--   A predicate saying $Z$ is the zero locus within $U$ of some set of multivariate polynomials.
-- source:
--   alpo.ge/statements_only, UniformBombieriLang.lean:19

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformBombieriLang
noncomputable section
namespace DynamicalSetting
open MvPolynomial Filter Topology
section basics
variable {k : Type} [Field k] {ι : Type}

def Closed (U Z : Set (ι → k)) : Prop := ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}


