-- Prove2me | Definitions.hex_75.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTerm
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTerm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:19:07.39261+00:00
-- url     : https://prove2.me/theorems/75874716-66ea-5b39-8a7b-bc66e118f94b
-- title:
--   Rs Term
-- statement:
--   Definitions and structural lemmas for Rs Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RsTerm.lean

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace GlobalTheory.JSW
open GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
def rsTerm {a b : ℕ} (σ : CG E a) (σ' : CG E b) (x : ℝ) (w : HeightOneSpectrum (𝓞 E)) (r : ℕ) : ℂ :=
  ((sat σ w).map fun α => (α : ℂ) ^ (r + 1)).sum * ((sat σ' w).map fun β => (starRingEnd ℂ (β : ℂ)) ^ (r + 1)).sum *
    (Ideal.absNorm w.asIdeal : ℂ) ^ (-(((r : ℂ) + 1) * (x : ℂ))) / ((r : ℂ) + 1)
def logRS (T : Finset (HeightOneSpectrum (𝓞 E))) {a b : ℕ} (σ : CG E a) (σ' : CG E b) (x : ℝ) : ℂ :=
  ∑' p : {w : HeightOneSpectrum (𝓞 E) // w ∉ T} × ℕ, rsTerm σ σ' x p.1.1 p.2
end GlobalTheory.JSW


