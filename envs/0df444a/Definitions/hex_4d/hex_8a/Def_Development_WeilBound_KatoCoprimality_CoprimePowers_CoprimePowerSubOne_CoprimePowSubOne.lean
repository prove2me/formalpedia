-- Prove2me | Definitions.hex_4d.hex_8a.Def_Development_WeilBound_KatoCoprimality_CoprimePowers_CoprimePowerSubOne_CoprimePowSubOne
-- name    : Development_WeilBound_KatoCoprimality_CoprimePowers_CoprimePowerSubOne_CoprimePowSubOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T18:09:46.326113+00:00
-- url     : https://prove2.me/theorems/4d8a682a-584e-5db3-b75e-3a79717bcb70
-- title:
--   Coprime Pow Sub One
-- statement:
--   Definitions and structural lemmas for Coprime Pow Sub One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/KatoCoprimality/CoprimePowers/CoprimePowerSubOne/CoprimePowSubOne.lean

import Mathlib
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Definitions.hex_fc.hex_94.Def_GroundTheory_PAdicHodge_FundamentalSeq
import Definitions.hex_52.hex_3c.Def_GroundTheory_PAdicHodge_SenTateCharClosure
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob
import Definitions.hex_ad.hex_71.Def_GroundTheory_PAdicHodge_BCrisRegularSenTate
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GaloisFrobeniusFixed
open GroundTheory.PAdicHodge GroundTheory.LocalField
variable (l : ℕ) [Fact l.Prime]
abbrev GQ : Type := PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l
abbrev Fld : Type := IntermediateField ℚ_[l] (PadicAlgCl l)
def chi0 : (PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) →* ℤ_[l]ˣ :=
  (cyclotomicCharacter (PadicAlgCl l) l).comp
    (MulSemiringAction.toRingAut (PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) (PadicAlgCl l))
variable {l}
def toBot (g : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) :
    PadicAlgCl l ≃ₐ[(⊥ : IntermediateField ℚ_[l] (PadicAlgCl l))] PadicAlgCl l :=
  { g.toRingEquiv with
    commutes' := fun x => by
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 x.2
      change g (x : PadicAlgCl l) = (x : PadicAlgCl l)
      rw [← hq, AlgEquiv.commutes] }
def σC (g : GQ l) : ℂ_[l] ≃+* ℂ_[l] := galCp (toBot g)
def χ (g : GQ l) : ℚ_[l] := ((chi0 l g : ℤ_[l]) : ℚ_[l])
def Ine (g : GQ l) : Prop := ∀ y : PadicAlgCl l, ‖y‖ ≤ 1 → ‖g y - y‖ < 1
def FixR (σ : GQ l) (a : ℕ) : Prop :=
  ∀ (ζ : PadicAlgCl l) (n : ℕ), 0 < n → n.Coprime l → ζ ^ n = 1 → σ ζ = ζ ^ (l ^ a)
end GaloisFrobeniusFixed
end


