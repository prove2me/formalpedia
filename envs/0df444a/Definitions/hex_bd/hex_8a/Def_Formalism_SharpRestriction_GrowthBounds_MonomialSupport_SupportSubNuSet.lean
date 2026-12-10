-- Prove2me | Definitions.hex_bd.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_SupportSubNuSet
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialSupport_SupportSubNuSet
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T01:03:23.188061+00:00
-- url     : https://prove2.me/theorems/bd8a1baf-f3f4-51ba-98d1-75267ade7c32
-- title:
--   Support Sub Nu Set
-- statement:
--   Definitions and structural lemmas for Support Sub Nu Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/SupportSubNuSet.lean

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_fd.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_MaxTwistDegreePderivLeAddOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
section Coef
variable {σ τ Kf : Type} [Field Kf]
def nuSet (F : MvPolynomial σ (MvPolynomial τ Kf)) : Finset (τ →₀ ℕ) :=
  F.support.biUnion fun mo => (F.coeff mo).support
end Coef
section XXLin
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J] [NeZero r]
  (Dt : SignedChainData p O r J) (d : TL J Dt.nL r → ℕ) (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ)
end XXLin
section Dec
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : ι → GLOps n K V) (ee : ι → (Fin n → ℤ) → Module.End K V)
def isoOn (I : Finset ι) : Set V := {x | ∃ ka : ι → Fin n → ℤ, ∀ i ∈ I, x ∈ isoSub (E i) (ka i)}
end Dec
end Formalism.MainNotions.LetterSubstitution


