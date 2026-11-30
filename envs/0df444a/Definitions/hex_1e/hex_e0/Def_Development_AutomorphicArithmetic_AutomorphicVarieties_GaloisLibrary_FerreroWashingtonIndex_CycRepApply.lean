-- Prove2me | Definitions.hex_1e.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_CycRepApply
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_CycRepApply
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:21:29.752742+00:00
-- url     : https://prove2.me/theorems/1ee03a9f-ea8d-4334-b7bd-3ba844aac7b4
-- title:
--   Cyc Rep Apply
-- statement:
--   Definitions and structural lemmas for Cyc Rep Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/CycRepApply.lean

import Definitions.hex_61.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_TwSingle
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
namespace UpperTheory.V.FW
abbrev Cl (K : Type) [Field K] [NumberField K] : Type := ClassGroup (𝓞 K)
section Cyc
variable (M : ℕ) [NeZero M] (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {M} ℚ L]
def clA (t : (ZMod M)ˣ) : Cl L →* Cl L := clMap (sg M L t)⁻¹.toRingEquiv
def cycRep : Representation ℤ (ZMod M)ˣ (Additive (Cl L)) :=
  (clRep L).comp (((sg M L).toMonoidHom).comp invMonoidHom)
def embT (φ : L →+* ℂ) (t : (ZMod M)ˣ) : L →+* ℂ := φ.comp (sg M L t).toRingEquiv.toRingHom
end Cyc
section Sign
variable {K ι : Type} [Field K] [NumberField K]
def sgn (e : ι → K →+* ℂ) (a : K) : ι → ZMod 2 := fun i => if (e i a).re < 0 then 1 else 0
def sgnE [IsCMField K] (e : ι → K →+* ℂ) : AddSubgroup (ι → ZMod 2) :=
  AddSubgroup.closure {f | ∃ u : (𝓞 K)ˣ, cE K ((u : 𝓞 K) : K) = ((u : 𝓞 K) : K) ∧ f = sgn e ((u : 𝓞 K) : K)}
variable (K) in

def UnrFin : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield K)) = 1
end Sign
end UpperTheory.V.FW
end


