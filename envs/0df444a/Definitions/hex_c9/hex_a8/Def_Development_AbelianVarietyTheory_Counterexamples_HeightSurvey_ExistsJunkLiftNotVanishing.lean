-- Prove2me | Definitions.hex_c9.hex_a8.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsJunkLiftNotVanishing
-- name    : Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsJunkLiftNotVanishing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:07:20.112368+00:00
-- url     : https://prove2.me/theorems/c9a86eb3-45ce-579a-bf47-8187cc12e7b5
-- title:
--   Exists Junk Lift Not Vanishing
-- statement:
--   Definitions and structural lemmas for Exists Junk Lift Not Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsJunkLiftNotVanishing.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory
open scoped TensorProduct ContDiff
namespace GlobalTheory.WeilTieCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}
def noFact (X : ThetaX D) : ThetaX D := { X with fact := fun _ _ => ∅ }
def allTied_noFact {A : TH.ProvA} (h : AllTied D X A) : AllTied D (noFact X) A where
  T := { h.T with }
  sm := h.sm
  ty := { h.ty with }
  W := { h.W with om_tw := { h.W.om_tw with } }
  unr := h.unr
  kf := { h.kf with }
  phiUp := h.phiUp
  B := { h.B with }
  real := h.real
  prov := h.prov
open Classical in

def junkLift (T : ThetaTied D X) (J : ∀ V W, X.Sch V W →ₗ[ℂ] X.cusp V →ₗ[ℂ] X.AF W) : ThetaX D :=
  { X with th := fun V W χ χ' =>
      if ResEta D (T.eChr χ) V.rank ∧ ResEta D (T.eChr χ') W.rank then X.th V W χ χ' else J V W }
def allTied_junkLift {A : TH.ProvA} (h : AllTied D X A) (J : ∀ V W, X.Sch V W →ₗ[ℂ] X.cusp V →ₗ[ℂ] X.AF W) :
    AllTied D (junkLift h.T J) A where
  T := { h.T with }
  sm := h.sm
  ty := { h.ty with }
  W := { h.W with
    om_tw := { h.W.om_tw with }
    th := fun V W χ χ' hne h1 h2 hs μ 𝓕 hv Φ F g => by
      have e : (junkLift h.T J).th V W χ χ' = X.th V W χ χ' := if_pos ⟨h1, h2⟩
      rw [e]
      exact h.W.th V W χ χ' hne h1 h2 hs μ 𝓕 hv Φ F g }
  unr := h.unr
  kf := { h.kf with }
  phiUp := h.phiUp
  B := { h.B with }
  real := h.real
  prov := h.prov
end GlobalTheory.WeilTieCheck
end


