-- Prove2me | Definitions.hex_1a.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclDescendPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafInclDescendPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:10:00.643708+00:00
-- url     : https://prove2.me/theorems/1aead4bd-5a8f-5c90-8bb1-4ecd1d388c2a
-- title:
--   Leaf Incl Descend Pf
-- statement:
--   Definitions and structural lemmas for Leaf Incl Descend Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafInclDescendPf.lean

import Definitions.hex_74.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjGluePf
import Theorems.hex_de.hex_26.Thm_LateralTheory_E_LeafObjGluePf_toR_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf
namespace LateralTheory.E.LeafInclDescendPf
def bcLift {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R R'' : Subalgebra k Ω} (h : R ≤ R'')
    {Y D : Scheme.{0}} {g : Y ⟶ Sp Ω} {q : D ⟶ Sp R} {v : Y ⟶ D} (w : v ≫ q = g ≫ toR R) :
    Y ⟶ pullback q (incl h) :=
  pullback.lift v (g ≫ toR R'') (by rw [Category.assoc, toR_eq, w])
def LeafInclPiece : Prop := ∀ (k : Type) [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {X : Scheme.{0}}
    (f : X ⟶ Sp Ω), FP f → ∀ (U W : X.Opens) (hWU : W ≤ U) (R : Subalgebra k Ω), R.FG →
    ∀ (DU DW : Scheme.{0}) (qU : DU ⟶ Sp R) (qW : DW ⟶ Sp R) (vU : U.toScheme ⟶ DU) (vW : W.toScheme ⟶ DW),
    FP qU → FP qW → ∀ (hU : IsPullback vU (U.ι ≫ f) qU (toR R)) (hW : IsPullback vW (W.ι ≫ f) qW (toR R)),
    ∃ R' : Subalgebra k Ω, R ≤ R' ∧ R'.FG ∧ ∀ (R'' : Subalgebra k Ω) (h : R ≤ R''), R' ≤ R'' →
      ∃ φ : pullback qW (incl h) ⟶ pullback qU (incl h), IsOpenImmersion φ ∧
        φ ≫ pullback.snd qU (incl h) = pullback.snd qW (incl h) ∧
        bcLift h hW.w ≫ φ = X.homOfLE hWU ≫ bcLift h hU.w
end LateralTheory.E.LeafInclDescendPf
end


