-- Prove2me | Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T20:51:19.819903+00:00
-- url     : https://prove2.me/theorems/d7e0bbf5-9c62-51fe-86be-52e05e8627a8
-- title:
--   Is Gauss
-- statement:
--   Definitions and structural lemmas for Is Gauss, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsGauss.lean

import Mathlib
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Formalism.Per
namespace GlobalTheory.PMon.Gauss
variable (l : ℕ) [Fact l.Prime]
def gA (ρ : ℝ) (a : Formalism.Per.Ainf l) : ℝ :=
  ⨆ n : ℕ, ‖(((a.coeff n).untilt : Formalism.Per.OC l) : ℂ_[l])‖ ^ ((1 : ℝ) / (l : ℝ) ^ n) * ρ ^ n
def IsGauss (ρ : ℝ) (N : Formalism.Per.Acris l → ℝ) : Prop :=
  (∀ x, 0 ≤ N x ∧ N x ≤ 1) ∧ (∀ x y, N (x + y) ≤ max (N x) (N y)) ∧ (∀ x, N (-x) = N x) ∧
    (∀ x y, N (x * y) = N x * N y) ∧
    ∀ a : Formalism.Per.Ainf l, N (algebraMap (Formalism.Per.Ainf l) (Formalism.Per.Acris l) a) = gA l ρ a
open Classical in

def gC (ρ : ℝ) (x : Formalism.Per.Acris l) : ℝ :=
  if h : ∃ N, IsGauss l ρ N then Classical.choose h x else 0
def vr (r : ℝ) (x : Formalism.Per.Acris l) : ℝ := -Real.logb l (gC l ((l : ℝ) ^ (-r)) x)
def zc : ℤ_[l] →+* Formalism.Per.Acris l := (algebraMap (Formalism.Per.Ainf l) (Formalism.Per.Acris l)).comp (Formalism.Per.zA l)
def tc (y : Formalism.Per.Fl l) : Formalism.Per.Acris l := algebraMap (Formalism.Per.Ainf l) (Formalism.Per.Acris l) (Formalism.Per.tm y)
abbrev φc : Formalism.Per.Acris l →+* Formalism.Per.Acris l := GlobalTheory.MemLoc.phiA l
end GlobalTheory.PMon.Gauss
end


