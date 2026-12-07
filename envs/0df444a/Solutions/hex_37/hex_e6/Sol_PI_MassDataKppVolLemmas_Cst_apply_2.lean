-- Prove2me | solution 2 for PI.MassDataKppVolLemmas.Cst_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:51.95324+00:00
-- url     : https://prove2.me/submissions/45d3f75b-3561-492e-a691-38fdd70cfa57

import Mathlib
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
open Classical
theorem solution (g1 g2 : ℕ) (v : HeightOneSpectrum (𝓞 I.F)) :
    cElt I g1 g2 v = if IsTyped I.F g1 g2 v then 0 else (((g1 * g2 : ℕ) : Fv I.F v))⁻¹ := by 
  rfl
