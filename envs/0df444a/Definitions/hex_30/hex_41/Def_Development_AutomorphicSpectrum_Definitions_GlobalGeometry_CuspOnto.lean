-- Prove2me | Definitions.hex_30.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:55:57.67712+00:00
-- url     : https://prove2.me/theorems/3041c692-2ea2-5c80-bfbd-a203057a6b1c
-- title:
--   Cusp Onto
-- statement:
--   Definitions and structural lemmas for Cusp Onto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/CuspOnto.lean

import Mathlib
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ar.ThA
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
def CuspOnto {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
    (Xo : Moduli Dw l) (c : Coeff l) {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) : Prop :=
  ∀ σ : c.F →+* ℂ, GoodEmb c σ → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), Dom a n → ∀ k : (U σ).Comp,
    ∀ P ∈ ((U σ).X k).SS (laU (U σ) a n k), ∃ (m : ℕ) (as : Fin m → ℂ) (fs : Fin m → Rul Xo c),
      (∀ i, fs i ∈ cusp Xo c U a n) ∧ ∀ x ∈ ((U σ).X k).dom, P x = ∑ i, as i * rdU (U σ) (fs i) k x
end GlobalTheory.CompanionTheory.Ar.ThA


