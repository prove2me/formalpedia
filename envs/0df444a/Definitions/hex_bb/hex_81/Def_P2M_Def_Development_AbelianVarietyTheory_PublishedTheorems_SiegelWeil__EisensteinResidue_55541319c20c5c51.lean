-- Prove2me | Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:37:12.587521+00:00
-- url     : https://prove2.me/theorems/bb81031f-a11c-5077-b4f5-02b911915741
-- title:
--   Eisenstein Residue
-- statement:
--   Definitions and structural lemmas for Eisenstein Residue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/EisensteinResidue.lean

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Published
open GlobalTheory.RegSch
def EisensteinResidue : Prop :=
  ∀ (D : D7) (V V₀ : HSp D) (r : ℕ) (d : HypDec V V₀ r), IsAniso V₀ → 0 < r →
  ∀ (l : Lvl V) (l₀ : Lvl V₀), l.Good → l₀.Good → Compat d l l₀ → HasIw d l.K →
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ h, PoleLE (sphericalEisensteinSeriesOnGroup d l.K h) (rhoH V r) 1 ∧ ResidueAt (sphericalEisensteinSeriesOnGroup d l.K h) (rhoH V r) κ
end GlobalTheory.Published
end


