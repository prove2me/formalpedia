-- Prove2me | Definitions.hex_02.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCoreD
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCoreD
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:36:39.468922+00:00
-- url     : https://prove2.me/theorems/029e44ce-717b-5bf6-9ee9-3194156b7d0c
-- title:
--   PSat Core D
-- statement:
--   Definitions and structural lemmas for PSat Core D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSatCoreD.lean

import Definitions.hex_8d.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCoreB
import Definitions.hex_dd.hex_59.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDiscreteUOfIsDiscrete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.SmGL GlobalTheory.CuspRep
open scoped TensorProduct
namespace PositivityTheory.Rg.Rs.SatakeVectors.Core
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
def evAt {m : ℕ} (U : Submodule ℂ (Sm E m)) (x : GA E m) : U →ₗ[ℂ] ℂ :=
  LinearMap.proj x ∘ₗ (Sm E m).subtype ∘ₗ U.subtype
end PositivityTheory.Rg.Rs.SatakeVectors.Core
end


