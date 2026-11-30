-- Prove2me | Definitions.hex_1e.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_UnipotentFundamentalDomain
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_UnipotentFundamentalDomain
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:15:45.430935+00:00
-- url     : https://prove2.me/theorems/1e280fdf-1775-5789-bc11-d5d6af77fb79
-- title:
--   Unipotent Fundamental Domain
-- statement:
--   Definitions and structural lemmas for Unipotent Fundamental Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/UnipotentFundamentalDomain.lean

import Mathlib
import Definitions.hex_45.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_EllipticCentralizerQuotientCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Set
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open scoped TensorProduct
namespace MassDataMassesW
section Bridge
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
def evInf (v : InfinitePlace X.B.I.F) : Ainf X.B.I.F →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding v).comp
    (Pi.evalRingHom (fun w : InfinitePlace X.B.I.F => w.Completion) v)
def thetaInf (v : InfinitePlace X.B.I.F) : Ainf X.B.I.F ⊗[X.B.I.F] X.B.I.E →+* ℂ :=
  letI : Algebra X.B.I.F ℂ := v.embedding.toAlgebra
  (Algebra.TensorProduct.lift
    ({ evInf X v with commutes' := fun a => evV_algebraMap X.B.I v a } : Ainf X.B.I.F →ₐ[X.B.I.F] ℂ)
    ({ X.B.I.φ v with commutes' := X.B.I.φ_over v } : X.B.I.E →ₐ[X.B.I.F] ℂ)
    (fun _ _ => Commute.all _ _)).toRingHom
end Bridge
end MassDataMassesW


