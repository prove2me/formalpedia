-- Prove2me | Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:38:13.28616+00:00
-- url     : https://prove2.me/theorems/626c6fa9-4301-597e-b09e-ff5aecfca674
-- title:
--   Valuation Det Basis Change
-- statement:
--   Definitions and structural lemmas for Valuation Det Basis Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ValuationDetBasisChange.lean

import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)
def UnramifiedAtLevelPrimes (A : AtTTied u) : Prop :=
  ∀ w, OverT D u w → (D.fm u).seenP w = true → ∀ v (x : 𝓞 D.host.E), A.res v x = 0 →
    (((D.what₂.places.ramIdx w : ℕ) : ℤ) : WithTop ℤ) ≤
      D.what₂.places.val w (D.embE (D.host.sigmaOf (D.eTau ((D.fm u).tauOf w v) : D.R.GG)
        (x : D.host.E)))
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases


