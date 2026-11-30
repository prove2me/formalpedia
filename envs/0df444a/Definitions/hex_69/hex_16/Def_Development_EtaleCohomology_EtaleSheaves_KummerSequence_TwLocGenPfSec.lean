-- Prove2me | Definitions.hex_69.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPfSec
-- name    : Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPfSec
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T21:54:16.054329+00:00
-- url     : https://prove2.me/theorems/6916380c-9f7c-5e08-9cab-c1035de6f17b
-- title:
--   Tw Loc Gen Pf Sec
-- statement:
--   Definitions and structural lemmas for Tw Loc Gen Pf Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/TwLocGenPfSec.lean

import Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC
namespace LateralTheory.E.H2CurveOrder.TwLocGenPfSec
def TwSecLoc : Prop := ∀ (q : ℕ) [NeZero q] (i : ℤ) (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)) (y : Sec (tw q i) U),
  Loc U fun V g => ∃ c : ℕ, Sec.res g y = c • twGen i (ζ.map g.appTop.hom)
end LateralTheory.E.H2CurveOrder.TwLocGenPfSec
namespace LateralTheory.E.H2CurveOrder.TwLocGenPfSec
def ZarPow : Prop := ∀ (q : ℕ) [NeZero q] (V : Scheme.{0}) (ζ ξ : Prim q Γ(V, ⊤)),
  Loc V fun W h => ∃ a : (ZMod q)ˣ, (ξ.map h.appTop.hom).1 = (ζ.map h.appTop.hom).1 ^ (a : ZMod q).val
end LateralTheory.E.H2CurveOrder.TwLocGenPfSec
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC
namespace LateralTheory.E.H2CurveOrder.TwLocGenPfSec
def AlgPow : Prop := ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A] (ζ ξ : Prim q A),
  ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ f ∈ s, ∃ (a : (ZMod q)ˣ) (n : ℕ), f ^ n * (ξ.1 - ζ.1 ^ (a : ZMod q).val) = 0
end LateralTheory.E.H2CurveOrder.TwLocGenPfSec
end
noncomputable section
open Polynomial GlobalTheory.EtC
namespace LateralTheory.E.H2CurveOrder.TwLocGenPfSec
end LateralTheory.E.H2CurveOrder.TwLocGenPfSec


