-- Prove2me | Definitions.hex_eb.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqnRatio
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqnRatio
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:10:18.738437+00:00
-- url     : https://prove2.me/theorems/eb61ccba-474f-5d83-8ef9-7a0aa1df1b3e
-- title:
--   Eqn Ratio
-- statement:
--   Definitions and structural lemmas for Eqn Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqnRatio.lean

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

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
open AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
namespace GlobalTheory.HtAdd
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F}
def eqnRatio (Y : FlagCpt Z e) {ι : Type} (s : Finset ι) (a : ι → Sym E) (n : ι → ℤ) (x : Y.Y.X) : Y.Y.Fnˣ :=
  (∏ i ∈ s, eqn (divOf Y (expo Dw (Finsupp.single (a i) 1))) x ^ n i) *
    (eqn (divOf Y (expo Dw (∑ i ∈ s, Finsupp.single (a i) (n i)))) x)⁻¹
end GlobalTheory.HtAdd


