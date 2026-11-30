-- Prove2me | Definitions.hex_98.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOverLaOfNotCharZero
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOverLaOfNotCharZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:47:37.924641+00:00
-- url     : https://prove2.me/theorems/9872ea50-be25-4e8b-bb65-3eb0238b1256
-- title:
--   Exists Over La Of Not Char Zero
-- statement:
--   Definitions and structural lemmas for Exists Over La Of Not Char Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsOverLaOfNotCharZero.lean

import Mathlib
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS)
open Formalism.L2.Pj
namespace GlobalTheory.LocalDepthCompare
section Places
variable {V K' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K'] [Algebra V K']
  [IsFractionRing V K']
variable {K : Type} [Field K] [NumberField K]
end Places
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
section Local
variable {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
variable {la : HeightOneSpectrum (𝓞 c.F)} {e : ℕ}
end Local
variable (Xo c)
def IndepOn (p : CDVR → Prop) (k : ℕ) : Prop :=
  ∀ (T : CDVR), p T → ∀ (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C C' : IntChart T io y) (e : ℕ)
    (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), nuLocC C e k a n = nuLocC C' e k a n
end GlobalTheory.LocalDepthCompare


