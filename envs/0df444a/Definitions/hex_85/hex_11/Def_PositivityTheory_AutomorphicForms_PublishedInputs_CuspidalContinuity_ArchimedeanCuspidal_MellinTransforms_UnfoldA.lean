-- Prove2me | Definitions.hex_85.hex_11.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_MellinTransforms_UnfoldA
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_MellinTransforms_UnfoldA
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:14.427737+00:00
-- url     : https://prove2.me/theorems/85113350-39b8-5690-bbf1-cdd56b65317c
-- title:
--   Unfold A
-- statement:
--   Definitions and structural lemmas for Unfold A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/MellinTransforms/UnfoldA.lean

import Definitions.hex_e9.hex_ef.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_MellinTransforms_Core1DOf
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Theorems.hex_40.hex_67.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_injective
import Theorems.hex_8b.hex_52.Thm_GroundTheory_Global_IdeleGroup_diagonal_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Global.RationalIdeles
open scoped NumberField.AdeleRing
namespace Ad3.GM.UnfoldingIntegralBis
abbrev Gam : Subgroup (IdeleGroup ℚ) := (IdeleGroup.diagonal ℚ).range
def gamEquiv : ℚˣ ≃ Gam := (MonoidHom.ofInjective (IdeleGroup.diagonal_injective ℚ)).toEquiv
instance countable_gam : Countable Gam := gamEquiv.surjective.countable
def iota (y : ℝ) : (InfiniteAdeleRing ℚ)ˣ :=
  IdeleGroup.toInfinite ℚ (moduleSection Rat.infinitePlace (expPos y))
def Rpos : Set (InfiniteAdeleRing ℚ)ˣ := {a | 0 < (realUnitsEquiv a : ℝ)}
end Ad3.GM.UnfoldingIntegralBis


