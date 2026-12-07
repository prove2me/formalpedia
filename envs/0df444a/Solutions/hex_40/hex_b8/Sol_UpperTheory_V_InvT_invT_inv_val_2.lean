-- Prove2me | solution 2 for UpperTheory.V.InvT.invT_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:40.699775+00:00
-- url     : https://prove2.me/submissions/214975d8-5fd0-4d24-957f-bf3abee2613e

import Mathlib
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.InvT
variable {R S : Type} [CommRing R] [CommRing S] {a : ℕ}
theorem solution (g : GL (Fin a) R) : ((invT a R g)⁻¹).val = g.valᵀ := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
