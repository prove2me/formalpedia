-- Prove2me | Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:59:13.614578+00:00
-- url     : https://prove2.me/theorems/83d02d56-30ba-5342-aefd-7606959719f8
-- title:
--   Loc Pt
-- statement:
--   Definitions and structural lemmas for Loc Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocPt.lean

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
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.FinComm
variable {F : Type} [Field F] [NumberField F]
def indO {κ : Type} (v : Pl F) : (κ → Fv F v) → ℂ :=
  Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1
def locOp (ψ : AddChar (AF F) ℂ) (v : Pl F) {κ : Type} [Fintype κ] (p : (κ → Fv F v) × (κ → Fv F v))
    (φ : (κ → Fv F v) → ℂ) : (κ → Fv F v) → ℂ :=
  fun x => psiLoc ψ v (x ⬝ᵥ p.2 + p.1 ⬝ᵥ p.2 / 2) * φ (x + p.1)
def locPt (v : Pl F) {κ : Type} (p : (κ → AF F) × (κ → AF F)) : (κ → Fv F v) × (κ → Fv F v) :=
  (fun i => evFin F v (p.1 i), fun i => evFin F v (p.2 i))
end GlobalTheory.FinComm


