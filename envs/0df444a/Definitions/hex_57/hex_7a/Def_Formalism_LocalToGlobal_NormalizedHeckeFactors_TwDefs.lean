-- Prove2me | Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
-- name    : Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T13:18:57.516349+00:00
-- url     : https://prove2.me/theorems/577a7909-c70f-51a3-ab5e-bdfcd0068d89
-- title:
--   Tw Defs
-- statement:
--   Definitions and structural lemmas for Tw Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwDefs.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions
open scoped NNReal
namespace Formalism.L2.TwC
section rings
variable (l : ℕ) [Fact l.Prime]
def intOf (K : IntermediateField ℚ_[l] (PadicAlgCl l)) : Subring (PadicAlgCl l) :=
  K.toSubalgebra.toSubring ⊓ (PadicAlgCl.valued l).v.integer
def clC (F : IntermediateField ℚ_[l] (PadicAlgCl l)) : Subring ℂ_[l] :=
  (F.toSubalgebra.toSubring.map (algebraMap (PadicAlgCl l) ℂ_[l])).topologicalClosure ⊓
    (PadicComplexInt l).toSubring
def Kt (K₀ L : Loc.FinExt l) : IntermediateField ℚ_[l] (PadicAlgCl l) :=
  K₀.1 ⊔ L.1 ⊔ Loc.MaximalUnramifiedExtension l
def muK (k : ℕ) : IntermediateField ℚ_[l] (PadicAlgCl l) :=
  IntermediateField.adjoin ℚ_[l] {x | x ^ (l ^ k) = 1}
end rings
section places
theorem placesOver_finite' (E : Type) [Field E] [NumberField E] (p : ℕ) (hp : p ≠ 0) :
    (placesOver E p).Finite := by
  have hp' : ((p : ℕ) : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hI : Ideal.span {((p : ℕ) : 𝓞 E)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hp'
  refine (Ideal.finite_factors hI).subset ?_
  intro v hv
  show v.asIdeal ∣ Ideal.span {((p : ℕ) : 𝓞 E)}
  rw [Ideal.dvd_span_singleton]
  exact hv
def pDC {R : Ranks} (H : Host R) (l : ℕ) : Finset (HeightOneSpectrum (𝓞 H.E)) :=
  (placesOver_finite' H.E (if l = H.pde then H.pde' else H.pde)
    (by split_ifs <;> first | exact H.pde'_prime.ne_zero | exact H.pde_prime.ne_zero)).toFinset
end places
end Formalism.L2.TwC


