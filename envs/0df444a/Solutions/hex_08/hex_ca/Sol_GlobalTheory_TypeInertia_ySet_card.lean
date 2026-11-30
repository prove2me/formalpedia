-- Prove2me | solution 1 for GlobalTheory.TypeInertia.ySet_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:53:19.655655+00:00
-- url     : https://prove2.me/submissions/ddf15c40-db9a-4e5f-bfa3-04aa1607200a

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyZeroOfDeRhamCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Formalism.MainNotions.PairedCharacterCondition Polynomial
open Classical
noncomputable section
open GlobalTheory GlobalTheory.TypeInertia
variable {D : D7}
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.TypeInertia
theorem _root_.solution {r : ℕ} {S : (ZMod g)[X]} (hSd : S.natDegree ≤ r) (c : (ZMod g)ˣ) :
    (ySet S c).card ≤ r + 2 := by
  unfold ySet
  refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (Multiset.toFinset_card_le _).trans ?_
    unfold Formalism.CyclotomicNorms.rootsBar
    refine (Polynomial.card_roots' _).trans ?_
    rw [Polynomial.natDegree_map]; exact hSd
  · exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
end GlobalTheory.TypeInertia
