-- Prove2me | solution 1 for GlobalTheory.TypeInertia.image_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:53:51.722629+00:00
-- url     : https://prove2.me/submissions/6c91f88e-fb7f-4784-b773-194541eaefef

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
theorem _root_.solution {Y : Finset (Formalism.CyclotomicNorms.Fbar g)} {N : ℕ} (h : ∀ y ∈ Y, y ≠ 0 ∧ y ^ N = 1) :
    ∀ y ∈ Y.image (·⁻¹), y ≠ 0 ∧ y ^ N = 1 := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨h1, h2⟩ := h z hz
  exact ⟨inv_ne_zero h1, by rw [inv_pow, h2, inv_one]⟩
end GlobalTheory.TypeInertia
