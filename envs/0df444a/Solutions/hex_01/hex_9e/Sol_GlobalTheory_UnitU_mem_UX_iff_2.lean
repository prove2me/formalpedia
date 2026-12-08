-- Prove2me | solution 2 for GlobalTheory.UnitU.mem_UX_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:37:36.916699+00:00
-- url     : https://prove2.me/submissions/740c164f-9c8f-4838-909a-f2acab7913e3

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.UnitU
variable {D : D7} {ρ : ℕ}
theorem solution (u : GL (Fin ρ) (AE D)) : u ∈ UX D ρ ↔ (u : Matrix (Fin ρ) (Fin ρ) (AE D)) ∈ uniSet D ρ := by 
  first | exact Iff.rfl | rfl | simp
