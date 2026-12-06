-- Prove2me | Definitions.hex_d3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzDeterminedBySchrodingerThetaValues
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzDeterminedBySchrodingerThetaValues
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:01:39.350071+00:00
-- url     : https://prove2.me/theorems/d32f4fd3-bbcd-5803-9b9c-12b0b963ab1e
-- title:
--   Adelic Schwartz Determined By Schrodinger Theta Values
-- statement:
--   Definitions and structural lemmas for Adelic Schwartz Determined By Schrodinger Theta Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzDeterminedBySchrodingerThetaValues.lean

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped Classical
namespace GlobalTheory.SchrodingerUniq
section Abstract
variable {G Y : Type} [AddCommGroup G] [AddCommGroup Y] (χ : Y → G → ℂ)
variable (c : G → ℂ)
def Good (a : G → ℂ) : Prop := (∀ ξ, ‖a ξ‖ ≤ 1) ∧ a 0 = 1 ∧ ∀ y, ∑' ξ, c ξ * χ y ξ * a ξ = 0
variable {χ c}
end Abstract
end GlobalTheory.SchrodingerUniq


