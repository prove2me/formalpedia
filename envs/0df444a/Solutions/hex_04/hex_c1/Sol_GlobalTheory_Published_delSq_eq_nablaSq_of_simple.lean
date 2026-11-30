-- Prove2me | solution 1 for GlobalTheory.Published.delSq_eq_nablaSq_of_simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:55:40.144975+00:00
-- url     : https://prove2.me/submissions/95b713c9-a145-4c7a-9c87-5fcf08503585

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_d2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyWordMemDualWeyl
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Theorems.hex_88.hex_bd.Thm_GlobalTheory_Published_isGLSubmodule_delSq
import Theorems.hex_8f.hex_ec.Thm_GlobalTheory_Published_delSq_ne_bot
import Theorems.hex_4b.hex_9b.Thm_Formalism_BasicNotions_factNatW
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual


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
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution (h : InducedSimpleLowestAlcove) (p : ℕ) (hp : p.Prime) (k : Type) [Field k]
    [CharP k p] (N : ℕ) (lam : DomWeight N)
    (hl : ∀ i j : Fin N, i < j → lam.w i - lam.w j + ((j : ℕ) - (i : ℕ) : ℤ) ≤ (p : ℤ)) :
    delSq k N lam = nablaSq k N lam :=
  ((h p hp k N lam hl).2 _ (Formalism.GradedWeylDivisibility.weylLeDual k N N le_rfl _ (factNatW N lam).1)
    (isGLSubmodule_delSq k N lam)).resolve_left (delSq_ne_bot k N lam)
end GlobalTheory.Published
