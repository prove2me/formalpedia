-- Prove2me | solution 1 for GlobalTheory.TypeInertia.alg_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:19:00.417748+00:00
-- url     : https://prove2.me/submissions/f9cbb418-6145-4ca7-8dd2-52b9f4434faf

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyZeroOfDeRhamCharacter
import Theorems.hex_52.hex_28.Thm_GlobalTheory_TypeInertia_pow_card_GL_eq_one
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
theorem _root_.solution {r N : ℕ} (hr : 1 ≤ r) (hN : Nat.card (GL (Fin r) (ZMod g)) ∣ N) (x : ZMod g) (hx : x ≠ 0) :
    algebraMap (ZMod g) (Formalism.CyclotomicNorms.Fbar g) x ≠ 0 ∧ (algebraMap (ZMod g) (Formalism.CyclotomicNorms.Fbar g) x) ^ N = 1 := by
  have h0 : algebraMap (ZMod g) (Formalism.CyclotomicNorms.Fbar g) x ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap (ZMod g) _).injective]; exact hx
  refine ⟨h0, ?_⟩
  obtain ⟨m, rfl⟩ := hN
  rw [pow_mul, pow_card_GL_eq_one hr h0 (X_sub_C_ne_zero x) (by rw [natDegree_X_sub_C]; exact hr)
    (by rw [map_sub, aeval_X, aeval_C, sub_self]), one_pow]
end GlobalTheory.TypeInertia
