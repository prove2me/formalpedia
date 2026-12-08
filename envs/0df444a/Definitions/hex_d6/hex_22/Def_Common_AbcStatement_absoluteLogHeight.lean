-- Prove2me | Definitions.hex_d6.hex_22.Def_Common_AbcStatement_absoluteLogHeight
-- name    : Common_AbcStatement_absoluteLogHeight
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:26.42341+00:00
-- url     : https://prove2.me/theorems/d62206c2-4ea2-52b8-8ac9-8388b8c67b61
-- title:
--   Absolute logarithmic height
-- statement:
--   The logarithmic height of an element of a number field, divided by the degree of the field over $\mathbb{Q}$.
-- source:
--   alpo.ge/statements_only, AbcInequalityFields.lean:17 (identical copy shared by AbcInequalityFields.lean, AbcInequalityRelative.lean, EffectiveMordell.lean, EffectiveMordellSharp.lean, EffectiveShafarevich.lean, MordellPlaneCurves.lean, SzpiroConjectureSharp.lean, UniformMordellCountSharp.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
section
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module
variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F


