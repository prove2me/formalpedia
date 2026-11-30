-- Prove2me | Definitions.hex_41.hex_86.Def_Development_AutomorphicArithmetic_CharacterBoxes_Supply
-- name    : Development_AutomorphicArithmetic_CharacterBoxes_Supply
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:35:04.870167+00:00
-- url     : https://prove2.me/theorems/4186a4be-e4db-4692-97ce-047ccc911bae
-- title:
--   Supply
-- statement:
--   Definitions and structural lemmas for Supply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/Supply.lean

import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_1c.hex_d5.Def_Development_AutomorphicArithmetic_CharacterBoxes_TwistForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.HC GlobalTheory.EX
abbrev FReq : Type 1 := ∀ (_ : Scale) (φ : Frame) (_ : HostAx φ) (_ : Finset φ.A) (_ : ℕ), Prop
namespace FReq
variable (G : FReq)
def req : HostReq := fun _ s R H _ => G s R.toFrame H.toHostAx H.TT R.t
def At {D : D7} (L : SizeData₂ D) : Prop := G L.sc D.R.toFrame D.host.toHostAx D.host.TT D.R.t
def pt : PtProp := fun _ L _ _ _ _ _ _ _ => G.At L
def cls (la : ℝ) : FamClass := fun Fm =>
  Fm.toFamCore.Windows la ∧ ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, G.At (Fm.L x i)
end FReq
def ExD (𝒜 : FamClass) (cT : ℝ → ℝ → ℝ) : Prop :=
  ∀ (la : ℝ) (G : FReq), 1 < la → HostExW la G.req →
    DC.DesignChoices (DC.WithTw fun Fm => 𝒜 Fm ∧ G.cls la Fm) 3 cT
def GChi (ψ : PChar) : FReq := fun s _ H TT t =>
  EAtH (Level.cyc ψ) H.toHostRaw TT s.x s.eps 4 ∧ VVle H.E t (Real.sqrt s.b)
end UpperTheory.Top
end


