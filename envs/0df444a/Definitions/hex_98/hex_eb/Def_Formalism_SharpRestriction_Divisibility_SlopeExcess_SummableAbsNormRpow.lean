-- Prove2me | Definitions.hex_98.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow
-- name    : Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:44:12.962834+00:00
-- url     : https://prove2.me/theorems/98eb63b2-1895-5771-ad9b-48a98b9fd94c
-- title:
--   Summable Abs Norm Rpow
-- statement:
--   Definitions and structural lemmas for Summable Abs Norm Rpow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/SummableAbsNormRpow.lean

import Mathlib
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology Asymptotics
namespace Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
section Sum
variable (K : Type) [Field K] [NumberField K]
end Sum
end Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
namespace Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
section Euler
variable {ι : Type} (q : ι → ℕ) (ε : ι → ℕ → ℂ) (n : ℕ)
def at' (i : ι) (j : ℕ) (s : ℂ) : ℂ := ε i j * ((q i : ℕ) : ℂ) ^ (-(2 * s + (j : ℂ)))
def ell (i : ι) (s : ℂ) : ℂ := ∑ j ∈ Finset.Icc 1 n, -Complex.log (1 - at' q ε i j s)
variable {q ε}
variable (hsum : ∀ σ : ℝ, 1 < σ → Summable (fun i => (q i : ℝ) ^ (-σ)))
include hsum
end Euler
end Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
namespace Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
open Formalism.MainNotions.SchurIrreducible Formalism.MainNotions.PDVS MeasureTheory
section Tail
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def qS (S : Finset (Pl F)) : {w : HeightOneSpectrum (𝓞 F) // Sum.inr w ∉ S} → ℕ := fun w => qNorm w.1
variable (E) in

def εS (n M : ℕ) (S : Finset (Pl F)) : {w : HeightOneSpectrum (𝓞 F) // Sum.inr w ∉ S} → ℕ → ℂ :=
  fun w j => etaV (E := E) w.1 ^ (M + n - j)
variable (E) in

def LL (n M : ℕ) (S : Finset (Pl F)) (s : ℂ) : ℂ := ∑' w, ell (qS S) (εS E n M S) n w s
def eqv (S : Finset (Pl F)) (hinf : ∀ v : NumberField.InfinitePlace F, Sum.inl v ∈ S) :
    {w : HeightOneSpectrum (𝓞 F) // Sum.inr w ∉ S} ≃ {v : Pl F // v ∉ S} :=
  Equiv.ofBijective (fun w => ⟨Sum.inr w.1, w.2⟩)
    ⟨fun a b h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)), fun ⟨v, hv⟩ => by
      cases v with
      | inl x => exact absurd (hinf x) hv
      | inr w => exact ⟨⟨w, hv⟩, rfl⟩⟩
end Tail
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E]
  [Algebra F E] {A B : Formalism.BasicNotions.HSpace E} (O : RFObj F E A B)
end Main
end Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
namespace Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions Formalism.MainNotions.PDVS Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.MainNotions.DIV.Proofs


