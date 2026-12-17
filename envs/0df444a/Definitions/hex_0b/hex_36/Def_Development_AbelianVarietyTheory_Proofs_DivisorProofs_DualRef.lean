-- Prove2me | Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:01:17.962529+00:00
-- url     : https://prove2.me/theorems/0b3603ed-e18c-5861-8c46-92e13506c126
-- title:
--   Dual Ref
-- statement:
--   Definitions and structural lemmas for Dual Ref, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualRef.lean

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex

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
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
namespace GlobalTheory.Mean4O
def Setup.DualRef {D : D7} (O : Setup D) : Prop :=
  ∀ (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) (x : DV.Rt D.what₂.Tau O.N) (z : Pts (O.var c) σ) (f : (O.var c).Fn),
    (divOf (O.Φ.C c) (O.ex x)).GeneratesAt (under z) f →
      (cxSt _).pn _ σ _ (O.met.h0 c σ (O.ex x)) ((cxSt _).cx _ σ f) z *
        (cxSt _).pn _ σ _ (O.met.h0 c σ (-O.ex x)) ((cxSt _).cx _ σ f⁻¹) z = 1
end GlobalTheory.Mean4O


