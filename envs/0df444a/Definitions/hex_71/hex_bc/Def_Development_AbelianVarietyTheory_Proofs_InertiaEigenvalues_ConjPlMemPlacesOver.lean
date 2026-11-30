-- Prove2me | Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:50:54.518096+00:00
-- url     : https://prove2.me/theorems/71bc9b21-a719-4dcc-87c2-5d1a8e4bb898
-- title:
--   Conj Pl Mem Places Over
-- statement:
--   Definitions and structural lemmas for Conj Pl Mem Places Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjPlMemPlacesOver.lean

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace GlobalTheory.TypePlaceCover
variable {R : Ranks} (H : Host R)
theorem conj_conj (x : H.E) : H.conj (H.conj x) = x := by
  apply H.φ₀.injective
  rw [H.toHostAx.conjE_apply, H.toHostAx.conjE_apply, Complex.conj_conj]
def conjInt : 𝓞 H.E →+* 𝓞 H.E := RingOfIntegers.mapRingHom (H.conj : H.E →+* H.E)
theorem conjInt_coe (x : 𝓞 H.E) : (conjInt H x : H.E) = H.conj x := rfl
theorem conjInt_conjInt (x : 𝓞 H.E) : conjInt H (conjInt H x) = x :=
  RingOfIntegers.ext (by rw [conjInt_coe, conjInt_coe, conj_conj])
def conjPl (w : HeightOneSpectrum (𝓞 H.E)) : HeightOneSpectrum (𝓞 H.E) :=
  ⟨w.asIdeal.comap (conjInt H), haveI := w.isPrime; Ideal.comap_isPrime _ _, fun h0 => w.ne_bot (by
    rw [eq_bot_iff]
    intro x hx
    have : conjInt H x ∈ w.asIdeal.comap (conjInt H) := by rwa [Ideal.mem_comap, conjInt_conjInt]
    rw [h0, Ideal.mem_bot] at this
    rw [Ideal.mem_bot, ← conjInt_conjInt H x, this, map_zero])⟩
end GlobalTheory.TypePlaceCover


