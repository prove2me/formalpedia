-- Prove2me | Definitions.hex_c2.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RfHopf
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_RfHopf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:59:39.717488+00:00
-- url     : https://prove2.me/theorems/c2ac7489-a98f-425a-9a84-545a537b0faf
-- title:
--   Rf Hopf
-- statement:
--   Definitions and structural lemmas for Rf Hopf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RfHopf.lean

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_14.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsCounitEqOneMulEqZeroOfIsNilpotent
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
open scoped TensorProduct
namespace PositivityTheory.HtPt.Rf
noncomputable def evGen (C : Type) {R A : Type} [Field C] [CommRing R] [Algebra R C]
    [CommRing A] [Algebra R A] {N : Type} (pt : N → (A →ₐ[R] R)) : C ⊗[R] A →ₐ[C] (N → C) :=
  AlgHom.pi fun x => Algebra.TensorProduct.lift (AlgHom.id C C) ((Algebra.ofId R C).comp (pt x))
    fun _ _ => Commute.all _ _
end PositivityTheory.HtPt.Rf


