-- Prove2me | Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
-- name    : Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:27:12.675701+00:00
-- url     : https://prove2.me/theorems/39f4470a-a067-4ff0-a269-f7addd293a9d
-- title:
--   Determinant In Torus
-- statement:
--   Definitions and structural lemmas for Determinant In Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/DeterminantInTorus.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.DeterminantInTorus
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
section One
variable (D : D7) (i : D.nd.Loc)
def IsRxBar (x : D.nd.X i) (r : GE D.nd →* GL (Fin D.R.nV) (Qbar (D.nd.l i))) : Prop :=
  Continuous (fun g => ((r g : GL (Fin D.R.nV) (Qbar (D.nd.l i))) :
    Matrix (Fin D.R.nV) (Fin D.R.nV) (Qbar (D.nd.l i)))) ∧
  IsSSRep r ∧
  ∀ w, SplitOut D.nd i w → ∀ (B : ValuationSubring D.nd.Om) (σ : GE D.nd),
    IsPlaceOver (F := D.host.E) B w → IsFrob (F := D.host.E) B (normV w) σ →
    ((r σ : GL (Fin D.R.nV) (Qbar (D.nd.l i))) :
        Matrix (Fin D.R.nV) (Fin D.R.nV) (Qbar (D.nd.l i))).charpoly =
      (heckePol D.nd i x w).map (iotaOQ D.nd D.naut i)
def CoeffLarge : Prop :=
  ∀ (x : D.nd.X i) (r : GE D.nd →* GL (Fin D.R.nV) (Qbar (D.nd.l i))), IsRxBar D i x r →
    ∃ h : GL (Fin D.R.nV) (Qbar (D.nd.l i)), ∀ (g : GE D.nd) (a b : Fin D.R.nV),
      ((h * r g * h⁻¹ : GL (Fin D.R.nV) (Qbar (D.nd.l i))) :
        Matrix (Fin D.R.nV) (Fin D.R.nV) (Qbar (D.nd.l i))) a b ∈ (D.naut.iotaQ i).range
def IsRx (x : D.nd.X i) (r : GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)) : Prop :=
  Continuous (fun g => ((r g : GL (Fin D.R.nV) (D.nd.O i)) : MatN D.nd i)) ∧
  IsSSRep (mapRep (toK D.nd i) r) ∧
  ∀ w, SplitOut D.nd i w → ∀ (B : ValuationSubring D.nd.Om) (σ : GE D.nd),
    IsPlaceOver (F := D.host.E) B w → IsFrob (F := D.host.E) B (normV w) σ →
    ((r σ : GL (Fin D.R.nV) (D.nd.O i)) : MatN D.nd i).charpoly = heckePol D.nd i x w
def DetInT (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) : Prop :=
  ∀ g : GE D.nd, ∃ P : Polynomial (D.nd.T i), ∀ x : D.nd.X i,
    P.map (evT D.nd i x) = ((r x g : GL (Fin D.R.nV) (D.nd.O i)) : MatN D.nd i).charpolyRev
def RxConcl : Prop :=
  ∃ r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)), (∀ x, IsRx D i x (r x)) ∧ DetInT D i r
def DetInTAll : Prop :=
  ∀ r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)), (∀ x, IsRx D i x (r x)) → DetInT D i r
end One
def RxBar_at (D : D7) : Prop :=
  ∀ (i : D.nd.Loc) (x : D.nd.X i), ∃ r, IsRxBar D i x r
def RxDetInT_at (D : D7) : Prop :=
  ∀ i : D.nd.Loc, CoeffLarge D i → RxConcl D i
def RxDetInTF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∀ x : ℝ, Fm.x1 < x → ∀ p : Fm.Ix x, RxDetInT_at (Fm.D x p)
def RxDetInT (C : FamClass) : Prop :=
  Closed C (fun Fm _ => RxDetInTF Fm)
end GlobalTheory.IndefiniteRowSideFullHecke.DeterminantInTorus
end


