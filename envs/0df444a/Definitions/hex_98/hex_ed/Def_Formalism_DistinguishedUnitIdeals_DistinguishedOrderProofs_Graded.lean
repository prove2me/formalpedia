-- Prove2me | Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T22:01:18.277399+00:00
-- url     : https://prove2.me/theorems/98ed1812-b700-42d8-98c4-48f97a8a9c5b
-- title:
--   Graded
-- statement:
--   Definitions and structural lemmas for Graded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
section tensor
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
end tensor
section lin
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]
end lin
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
section hahn
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
def cfH (i : ℤ) : Amb LL Ks D →+ Ks ⊗[LL] D where
  toFun f := cf f i
  map_zero' := rfl
  map_add' _ _ := rfl
def Ti (Lev : Level LL Ks Δ) (D : Type) [AddCommGroup D] [Module LL D] (i : ℤ) :
    Module.End LL (Ks ⊗[LL] D) :=
  ((Lev.u ^ i : LLˣ) : LL) • tD D Lev.σ
end hahn
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace SlopeTestRemainingChoices
section
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
end
end SlopeTestRemainingChoices
end Formalism.ExponentWindows.G
namespace Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace SlopeTestRemainingChoices
section
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]
end
end SlopeTestRemainingChoices
end Formalism.ExponentWindows.G
namespace Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
end Formalism.ExponentWindows.G
namespace Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace SlopeTestRemainingChoices
section
variable {O : Type} [CommRing O] {B : E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : E.Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  {S : E.LevelData L c ell Λ r} {LL : Type} [Field LL] [Algebra O LL]
  {Ks : ℕ → Type} [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] {Δ D : Type}
  [AddCommGroup D] [Module LL D]
end
end SlopeTestRemainingChoices
end Formalism.ExponentWindows.G
namespace Formalism.ExponentWindows.G
end Formalism.ExponentWindows.G


