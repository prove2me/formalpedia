-- Prove2me | solution 1 for GlobalTheory.TameRecPlace.intValuation_exp_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:22:25.254851+00:00
-- url     : https://prove2.me/submissions/18038e72-ec4b-49f5-b411-0545ec61c736

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_39.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameEisensteinExtensionUniqueTotallyRamifiedPlac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.TameRecPlace
namespace GlobalTheory.TameRecPlace
theorem _root_.solution {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x : 𝓞 L) (h1 : x ∈ w.asIdeal) (h2 : x ∉ w.asIdeal ^ 2) :
    w.intValuation x = WithZero.exp (-1 : ℤ) := by
  have h0 : x ≠ 0 := by
    rintro rfl
    exact h2 (Submodule.zero_mem _)
  have ha : w.intValuation x ≤ WithZero.exp (-((1 : ℕ) : ℤ)) :=
    (w.intValuation_le_pow_iff_mem x 1).mpr (by simpa using h1)
  have hb : ¬ w.intValuation x ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := fun h =>
    h2 ((w.intValuation_le_pow_iff_mem x 2).mp h)
  rw [w.intValuation_if_neg h0] at ha hb ⊢
  rw [WithZero.exp_le_exp] at ha hb
  rw [WithZero.exp_inj]
  omega
end GlobalTheory.TameRecPlace
