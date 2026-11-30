-- Prove2me | Definitions.hex_1b.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisAltTer
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisAltTer
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:06:34.653238+00:00
-- url     : https://prove2.me/theorems/1ba8caa2-e06d-598b-ac45-7547bfed004c
-- title:
--   Imports Bis Alt Ter
-- statement:
--   Definitions and structural lemmas for Imports Bis Alt Ter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsBisAltTer.lean

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver secOver secMOver)
def OneBlockPrime.Statement : Prop :=
  ∀ (F : Type) [Field F] (κ : Type) [Fintype κ] (Ω : Type) [Field Ω] [Algebra F Ω] (x' : κ → Ω),
    (∃ i, x' i ≠ 0) → NumbersDVR.IsMultiProjPrime (mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x'))
def OneBlockHilbFn.Statement : Prop :=
  ∀ (F : Type) [Field F] (κ : Type) [Fintype κ] (Ω : Type) [Field Ω] [Algebra F Ω] (x' : κ → Ω) (n : ℕ),
    NumbersDVR.hilbFn (mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x')) (fun _ => (n : ℤ)) =
      (Module.finrank F (secMOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => n)) : ℤ)
def ReindexDim.Statement : Prop :=
  ∀ (F : Type) [Field F] (κ : Type) [Fintype κ] (Ω : Type) [Field Ω] [Algebra F Ω] (x' : κ → Ω) (N : ℕ)
    (e : κ ≃ Fin (N + 1)),
    ringKrullDim (NumbersDVR.MRing (fun _ : Unit => κ) F ⧸ mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x')) =
      ringKrullDim (Kleiman.Poly F N ⧸ Kleiman.primeOf (S := F) (x' ∘ e.symm))
def ReindexPiece.Statement : Prop :=
  ∀ (F : Type) [Field F] (κ : Type) [Fintype κ] (Ω : Type) [Field Ω] [Algebra F Ω] (x' : κ → Ω) (N : ℕ)
    (e : κ ≃ Fin (N + 1)) (n : ℕ),
    secMOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => n) = (Kleiman.coordGraded F (x' ∘ e.symm)).piece (n : ℤ)
def ReindexSecs.Statement : Prop :=
  ∀ (F : Type) [Field F] (κ : Type) [Fintype κ] (Ω : Type) [Field Ω] [Algebra F Ω] (x' : κ → Ω) (N : ℕ)
    (e : κ ≃ Fin (N + 1)) (n : ℤ),
    secOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => n) = (Kleiman.twistSys F (x' ∘ e.symm) n).secs
section Inhabitants
open IndefiniteRowSideFullHecke.Kleiman2
variable (F : Type) [Field F]
end Inhabitants
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


