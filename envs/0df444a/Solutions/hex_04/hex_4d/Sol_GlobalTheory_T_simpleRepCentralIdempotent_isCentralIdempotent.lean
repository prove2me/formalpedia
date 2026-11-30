-- Prove2me | solution 1 for GlobalTheory.T.simpleRepCentralIdempotent_isCentralIdempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:11:30.185237+00:00
-- url     : https://prove2.me/submissions/832f9578-becb-4721-9a9a-40f8da27dabe

import Mathlib
import Definitions.hex_38.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SimpleRepCentralIdempotentIsCentralIdempotent
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_38.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoBlockEqZeroIff
import Definitions.hex_5c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SimpleRepCentralIdempotentIsCentralIdempotentStatement
import Theorems.hex_7b.hex_5e.Thm_GlobalTheory_SerOSys_zIdem_centralIdempotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.NT GlobalTheory.SerOSys
open Polynomial CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Γ : Type} [Group Γ] [Fintype Γ] (τ : FDRep ℂ Γ), Simple τ → zIdem τ * zIdem τ = zIdem τ ∧ ∀ a, zIdem τ * a = a * zIdem τ := by
  first | exact @GlobalTheory.SerOSys.zIdem_centralIdempotent | exact GlobalTheory.SerOSys.zIdem_centralIdempotent | (intros; apply GlobalTheory.SerOSys.zIdem_centralIdempotent <;> assumption)
end _root_.GlobalTheory.T
