-- Prove2me | Definitions.hex_35.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPtZeroNeZero
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPtZeroNeZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T00:23:11.241073+00:00
-- url     : https://prove2.me/theorems/35a1d0ab-acdf-5289-bc82-2db5b24bcc89
-- title:
--   Generic Pt Zero Ne Zero
-- statement:
--   Definitions and structural lemmas for Generic Pt Zero Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/GenericPtZeroNeZero.lean

import Mathlib
import Definitions.hex_d4.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Fintype
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver)
def ModelNumEq.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ) (e : ι k₀ ≃ Fin (N + 1)),
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀ → ∀ (d : ℕ) (βs : Fin d → K → ℤ)
      (Qs : Fin d → Kleiman.LineBundle F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)),
      (∀ j (c : ℤ), ((Qs j).twist (Kleiman.twistSys F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) c)).secs =
          secOver F y (βs j + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀)) →
      Kleiman.IsSubvar (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)
          (Kleiman.primeOf (S := F) (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) d →
      Kleiman.interNum (Kleiman.primeOf (S := F) (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm))
          (fun j => (Qs j).toSubSystem) =
        NumbersDVR.intNum F (mIdealOver F y) βs
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


