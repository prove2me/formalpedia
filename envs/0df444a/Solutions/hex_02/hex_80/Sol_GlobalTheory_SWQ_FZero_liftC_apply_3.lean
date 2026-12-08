-- Prove2me | solution 3 for GlobalTheory.SWQ.FZero.liftC_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:04:13.05324+00:00
-- url     : https://prove2.me/submissions/6773a246-bb28-4d17-981c-0c3df6dabed7

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_ae.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyRealSelfAnnihilatorAdeleCharacterStatement
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOneStatement
import Definitions.hex_22.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicPeriodicContinuousEqZeroOfFourierCoeff
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal ComplexConjugate Pointwise
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FZero
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
variable {ψ : AddChar (AF F) ℂ} {a : Fin N → F}
theorem solution (hL : ∀ u, u ∈ Lat F N ↔ ∃ ξ, u = rat ξ) (f : (Fin N → AF F) → ℂ)
    (hf : ∀ ξ u, f (rat ξ + u) = f u) (hc : Continuous f) (u : Fin N → AF F) :
    liftC hL f hf hc (u : Q F N) = f u := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
