-- Prove2me | Definitions.hex_a4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleBranchingIffIsBranching
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleBranchingIffIsBranching
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:00:11.772204+00:00
-- url     : https://prove2.me/theorems/a45382f0-f1dd-526b-98e7-352720830b24
-- title:
--   Admissible Branching Iff Is Branching
-- statement:
--   Definitions and structural lemmas for Admissible Branching Iff Is Branching, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdmissibleBranchingIffIsBranching.lean

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_a6.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_RootMultiplicityCancellation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.InertialTypesCmp
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open Formalism.MainNotions.SumRepresentations.At GlobalTheory.IndefiniteRowSideFullHecke.InertiaTypeCancellation
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
def ClauseQ : Prop :=
  ∀ (i : N.Loc) (P : A.AV i) (w : PlE H), (w ∈ N.S i ∨ w ∈ N.Q i) →
    (w ∈ N.Q i ∨ (Del N i ∧ (w ∈ placesOver H.E H.pde ∨ (N.l i = H.pde ∧ w ∈ placesOver H.E H.pde')))) →
    A.mono0 (A.locV i P w) ∧ ∀ σ ∈ Ine (F := H.E) (N.plOm.1 w),
      A.inePol (A.locV i P w) σ = (X - 1) ^ R.r * (X - C (iotaO N A i (chi1 N i σ))) ^ R.t
def ClauseG : Prop :=
  ∀ (i : N.Loc) (P : A.AV i) (w : PlE H), w ∈ N.S i → (∃ k, w ∈ placesOver H.E (H.g k)) →
    TameGen N (N.plOm.1 w) (N.gam0 i w) →
    (A.inePol (A.locV i P w) (N.gam0 i w)).rootMultiplicity (iotaO N A i (chi1 N i (N.gam0 i w))) ≤ R.t →
    ∃ a b : A.LP w, A.locV i P w = A.lpSum a b ∧ A.lpDim a = R.r ∧ A.lpDim b = R.t ∧ A.mono0 b ∧
      ∀ σ ∈ Ine (F := H.E) (N.plOm.1 w), A.inePol b σ = (X - C (iotaO N A i (chi1 N i σ))) ^ R.t
def ClauseC : Prop := ∀ w (a b c : A.LP w), A.lpSum a c = A.lpSum b c → a = b
def Rest : Prop :=
  ∀ (i : N.Loc) (P : A.AV i) (k : Fin 2) (w : PlE H), w ∈ placesOver H.E (H.g k) →
    w ∉ placesOver H.E (N.l i) →
    (A.inePol (A.locV i P w) (N.gam0 i w)).rootMultiplicity (chiC N A i (N.gam0 i w)) ≤ R.t →
    A.lpDim (A.locV i P w) = R.nV ∧
    (A.inePol (A.locV i P w) (N.gam0 i w) = 0 →
      ∃ a b : A.LP w, A.locV i P w = A.lpSum a b ∧ A.lpDim b = R.t ∧ HasInertia N A i w b 0 R.t)
def Regular : Prop :=
  ∀ (i : N.Loc) (P : A.AV i) (k : Fin 2) (w : PlE H), w ∈ placesOver H.E (H.g k) →
    w ∉ placesOver H.E (N.l i) →
    A.lpDim (A.locV i P w) = R.nV ∧ A.inePol (A.locV i P w) (N.gam0 i w) ≠ 0
end GlobalTheory.InertialTypesCmp
end


