-- Prove2me | Definitions.hex_29.hex_f8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_CrdTemperate
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_CrdTemperate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:20.590352+00:00
-- url     : https://prove2.me/theorems/29f82836-fd87-502a-8aba-9cebc112d94f
-- title:
--   Crd Temperate
-- statement:
--   Definitions and structural lemmas for Crd Temperate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealTemperedBounds/CrdTemperate.lean

import Definitions.hex_ac.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_StSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix LineDeriv
namespace Ad3.LR
def eU (r : Fin 2) (c : Fin 3) : M23 := fun r' c' => if r' = r ∧ c' = c then 1 else 0
def pol (i j : Fin 3) (X : M23) : M23 := fun r c => if c = j then X r i else 0
def crd (r : Fin 2) (i : Fin 3) (X : M23) : ℂ := ((X r i : ℝ) : ℂ)
def Dc (i j : Fin 3) : Sw →L[ℂ] Sw :=
  (∑ r : Fin 2, (SchwartzMap.smulLeftCLM ℂ (crd r i)).comp (lineDerivOpCLM ℂ Sw (eU r j))) +
    if i = j then ContinuousLinearMap.id ℂ Sw else 0
def Dp (i j : Fin 3) : Module.End ℂ Sw := (Dc i j).toLinearMap
end Ad3.LR


