-- Prove2me | Definitions.hex_ba.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftConductor
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftConductor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:42.912488+00:00
-- url     : https://prove2.me/theorems/bac3f547-c3e5-5ac0-9660-1edd93d87459
-- title:
--   Newform Lift Conductor
-- statement:
--   Definitions and structural lemmas for Newform Lift Conductor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftConductor.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_0a.hex_c8.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle_of_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
namespace GlobalTheory.CompanionTheory.NewformLiftConductor
open Ad3 Ad3.R
section Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end Loc
section Glob
open IdeleGroup (finiteUnitsSingle finiteComponent ofFinite prodEquiv diagonal finiteComponent_finiteUnitsSingle finiteComponent_finiteUnitsSingle_of_ne ofFinite_finiteUnitsSingle)
abbrev fs (v : Pl) (a : (Qv v)ˣ) : Afˣ := finiteUnitsSingle v a
end Glob
section Main
open IdeleGroup (finiteUnitsSingle finiteComponent ofFinite prodEquiv diagonal)
variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {ω : HeckeCharacter ℚ}
end Main
end GlobalTheory.CompanionTheory.NewformLiftConductor
end


