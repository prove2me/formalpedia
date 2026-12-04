-- Prove2me | solution 2 for GlobalTheory.TypeInertia.mem_rootsBar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:44:25.034147+00:00
-- url     : https://prove2.me/submissions/cf043cc6-bb30-49c5-b588-79a6c316769a

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyZeroOfDeRhamCharacter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution {S : (ZMod g)[X]} (hS : S ≠ 0) {y : Formalism.CyclotomicNorms.Fbar g} :
    y ∈ Formalism.CyclotomicNorms.rootsBar S ↔ aeval y S = 0 := by
  unfold Formalism.CyclotomicNorms.rootsBar
  rw [Polynomial.mem_roots', Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
  exact ⟨fun h => h.2, fun h => ⟨(Polynomial.map_ne_zero_iff (algebraMap (ZMod g) _).injective).2 hS, h⟩⟩
end GlobalTheory.TypeInertia
