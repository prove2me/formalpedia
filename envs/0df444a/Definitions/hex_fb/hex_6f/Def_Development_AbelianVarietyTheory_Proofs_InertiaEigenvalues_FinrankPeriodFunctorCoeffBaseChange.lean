-- Prove2me | Definitions.hex_fb.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankPeriodFunctorCoeffBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankPeriodFunctorCoeffBaseChange
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:52:38.087254+00:00
-- url     : https://prove2.me/theorems/fb6f9a38-9362-4985-ad4b-10282d839f2d
-- title:
--   Finrank Period Functor Coeff Base Change
-- statement:
--   Definitions and structural lemmas for Finrank Period Functor Coeff Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankPeriodFunctorCoeffBaseChange.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.CoeffBC
section General
variable {L L' : Type} [Field L] [Field L'] [Algebra L L'] {ι : Type} [Fintype ι] [DecidableEq ι]
  {M M' : Type} [AddCommGroup M] [Module L M] [AddCommGroup M'] [Module L' M'] [Module L M']
  {N N' : Type} [AddCommGroup N] [Module L N] [AddCommGroup N'] [Module L' N'] [Module L N']
def IsCoord (u : ι → L') (J : M →ₗ[L] M') (π : ι → M' →ₗ[L] M) : Prop :=
  (∀ x, ∑ k, u k • J (π k x) = x) ∧ ∀ k l m, π k (u l • J m) = if k = l then m else 0
def Rel (π : ι → M' →ₗ[L] M) (S : Submodule L M) (S' : Submodule L' M') : Prop :=
  ∀ x, x ∈ S' ↔ ∀ k, π k x ∈ S
variable {u : ι → L'} {J : M →ₗ[L] M'} {π : ι → M' →ₗ[L] M}
  {JN : N →ₗ[L] N'} {πN : ι → N' →ₗ[L] N}
end General
end GlobalTheory.CoeffBC


