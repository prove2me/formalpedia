-- Prove2me | Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:59:43.35762+00:00
-- url     : https://prove2.me/theorems/af6b7b1f-8cbb-50a2-b136-2ab4995a7508
-- title:
--   DHReal Ad Smul
-- statement:
--   Definitions and structural lemmas for DHReal Ad Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DHRealAdSmul.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
noncomputable section
namespace GlobalTheory.ThetaDecay
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
def dH (ψ : AddChar (AF F) ℂ) (w : (κ → AF F) × (κ → AF F)) (Φ : (κ → AF F) → ℂ) : (κ → AF F) → ℂ :=
  fun x => deriv (fun t : ℝ => schr ψ (realAd F t • w) Φ x) 0
def wordH (ψ : AddChar (AF F) ℂ) (l : List ((κ → AF F) × (κ → AF F))) (Φ : (κ → AF F) → ℂ) : (κ → AF F) → ℂ :=
  l.foldr (dH ψ) Φ
def IsArch (w : (κ → AF F) × (κ → AF F)) : Prop :=
  ∀ i, At (evI F) (w.1 i) ∧ At (evI F) (w.2 i)
open scoped Classical in

def IsArchUnit (w : (κ → AF F) × (κ → AF F)) : Prop :=
  IsArch w ∧ ∀ i, ‖evI F (w.1 i)‖ ≤ 1 ∧ ‖evI F (w.2 i)‖ ≤ 1
end GlobalTheory.ThetaDecay
end


