-- Prove2me | Definitions.hex_f7.hex_21.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_OneSquareClosed
-- name    : Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_OneSquareClosed
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:36:38.988611+00:00
-- url     : https://prove2.me/theorems/f721cbea-7431-5f60-83f4-bb306de5aa9e
-- title:
--   One Square Closed
-- statement:
--   Definitions and structural lemmas for One Square Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/OneSquareClosed.lean

import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_37.hex_dd.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_OneSquareLeaf_LeafOneSquareFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw conjPl)
open Formalism.PairingDivisionLocalBalance (Pl wt)
open Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
noncomputable section
namespace GlobalTheory.Square
def RatioIn : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (σ₀ : K →+* ℂ) (S : Sq K) (hd y : ℕ), S.OK hd y →
  ∀ (w : Pl K) (cw : ℂ) (zA zA' : K) (zT zTd : ℤ → K) (gT : ℤ → ℤ) (n0 : ℤ → ℝ) (er dl : ℝ) (T : Type) (S0 : Finset T)
    (cc qq : T → ℕ), (∀ v ∈ S0, 0 < qq v) → S.Twisted σ₀ w cw zA zA' zT zTd gT n0 er dl S0 cc qq →
    ∃ r : K, r ≠ 0 ∧ σ₀ r * S.base.c = cw
def OneSquareClosed : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (σ₀ : K →+* ℂ) (m : ℕ) (T : Type)
    (r0 : Fin m × Fin m → K) (rw : Pl K → Fin m × Fin m → K) (Se Sd : Finset ℕ) (dd hd yy : Fin m × Fin m → ℕ)
    (N : ℕ) (S0 : Finset T) (cc qq ee : T → ℕ) (zA zA' : Fin m × Fin m → K) (zT : Fin m × Fin m → ℤ → K)
    (zTd : Fin m × Fin m → Bool → ℤ → K) (gT : Fin m × Fin m → ℤ → Pl K → ℤ) (ch : Pl K → Bool)
    (N0 : Fin m × Fin m → ℤ → ℕ → ℝ) (dl : Pl K → ℝ)
    (S : Fin m × Fin m → Sq K) (cw : Pl K → Fin m × Fin m → ℂ),
    (∀ l ∈ Se, l.Prime) → (∀ ij, dd ij = 2 * hd ij) → (∀ ij, dd ij ≤ 2 * N) → (∀ ij, yy ij + 1 ≤ m) →
    (∀ q ∈ S0, cc q ≤ ee q) → (∀ q ∈ S0, 0 < qq q) → (∀ w, 0 ≤ dl w) →
    (∀ ij (s : ℤ), 1 ≤ s → s ≤ hd ij → ∀ l ∈ Sd, 0 ≤ N0 ij s l) →
    (∀ ij, (S ij).OK (hd ij) (yy ij)) →
    (∀ ij, σ₀ (r0 ij) * (S ij).base.c = (S ij).base.c) →
    (∀ w ij, σ₀ (rw w ij) * (S ij).base.c = cw w ij) →
    (∀ w ij, cw w ij = (S ij).base.c ∨
      (S ij).Twisted σ₀ w (cw w ij) (zA ij) (zA' ij) (zT ij) (zTd ij (ch w)) (fun s => gT ij s w)
        (fun s => wt Sd (N0 ij s) w) (wt Se (fun l => 1 / (l : ℝ) ^ 2) w) (dl w) S0 cc qq) →
    SquareCoefficientsCondition r0 rw Se Sd dd hd yy N S0 cc qq ee zA zA' zT zTd gT ch N0 dl
end GlobalTheory.Square


