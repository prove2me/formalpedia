-- Prove2me | Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:34:08.998435+00:00
-- url     : https://prove2.me/theorems/20f7d44f-4a05-4fd1-b69a-7036fad152be
-- title:
--   Rb Proj
-- statement:
--   Definitions and structural lemmas for Rb Proj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbProj.lean

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
namespace PositivityTheory.HtPt.Rb
section general
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]
noncomputable def projL (χ : MulChar F R) : (N → C) →ₗ[R] (N → C) where
  toFun := proj χ
  map_add' g h := by
    funext x
    simp [proj, mul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    funext x
    simp only [proj, Pi.smul_apply, Algebra.smul_def, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
end general
end PositivityTheory.HtPt.Rb


