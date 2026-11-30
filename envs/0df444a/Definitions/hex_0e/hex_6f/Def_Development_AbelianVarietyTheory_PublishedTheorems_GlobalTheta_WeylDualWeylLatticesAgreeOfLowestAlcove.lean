-- Prove2me | Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:47:33.40817+00:00
-- url     : https://prove2.me/theorems/0e6fc6e7-31bc-45f3-9111-7c9256e9a897
-- title:
--   Weyl Dual Weyl Lattices Agree Of Lowest Alcove
-- statement:
--   Definitions and structural lemmas for Weyl Dual Weyl Lattices Agree Of Lowest Alcove, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/WeylDualWeylLatticesAgreeOfLowestAlcove.lean

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_d2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyWordMemDualWeyl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions
noncomputable section
namespace GlobalTheory.Published
def IsGLSubmodule (k : Type) [Field k] (N : ℕ) (lam : DomWeight N)
    (M : Submodule k (MvPolynomial (Fin N × Fin N) k)) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A] (g : GL (Fin N) A), ∀ f ∈ M,
    sqAct A N lam g (map (algebraMap k A) f) ∈
      Submodule.span A (map (algebraMap k A) '' (M : Set (MvPolynomial (Fin N × Fin N) k)))
def InducedSimpleLowestAlcove : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k : Type) [Field k] [CharP k p] (N : ℕ) (lam : DomWeight N),
    (∀ i j : Fin N, i < j → lam.w i - lam.w j + ((j : ℕ) - (i : ℕ) : ℤ) ≤ (p : ℤ)) →
    nablaSq k N lam ≠ ⊥ ∧
      ∀ M : Submodule k (MvPolynomial (Fin N × Fin N) k), M ≤ nablaSq k N lam →
        IsGLSubmodule k N lam M → M = ⊥ ∨ M = nablaSq k N lam
end GlobalTheory.Published


