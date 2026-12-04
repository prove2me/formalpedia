-- Prove2me | solution 1 for GlobalTheory.BlochKatoAnn.exact_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:12:27.149511+00:00
-- url     : https://prove2.me/submissions/5d519f20-73f4-48ae-812e-2760d0eab868

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_83.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1DualPairStatement
import Definitions.hex_7a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CupProductFiniteClassesCoboundaryStatement
import Definitions.hex_6b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualityDegreeOneContinuousCocyclesStatement
import Definitions.hex_7f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1fDeRhamStatement
import Definitions.hex_2d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFiltrationDualityStatement
import Definitions.hex_51.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoExactAnnihilatorsPeriodDatum
import Theorems.hex_7c.hex_fa.Thm_GlobalTheory_BlochKatoAnn_mem_rorth
import Theorems.hex_bc.hex_b0.Thm_GlobalTheory_BlochKatoAnn_finrank_rorth
import Theorems.hex_2d.hex_23.Thm_GlobalTheory_BlochKatoAnn_rorth_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.BlochKatoAnn
variable {k Z Z' : Type} [Field k] [AddCommGroup Z] [Module k Z] [AddCommGroup Z'] [Module k Z']
  [FiniteDimensional k Z] [FiniteDimensional k Z']
namespace GlobalTheory.BlochKatoAnn
theorem _root_.solution (β : Z →ₗ[k] Z' →ₗ[k] k) (W : Submodule k Z) (W' : Submodule k Z')
    (hW : LinearMap.ker β ≤ W) (hW' : LinearMap.ker β.flip ≤ W')
    (hort : ∀ a ∈ W, ∀ b ∈ W', β a b = 0)
    (hdim : finrank k W + finrank k W' = finrank k Z + finrank k (LinearMap.ker β.flip)) :
    rorth β W = W' ∧ rorth β.flip W' = W := by
  have hT := finrank_rorth β ⊤ (le_top)
  rw [rorth_top, finrank_top] at hT
  have hA := finrank_rorth β W hW
  have hB := finrank_rorth β.flip W' hW'
  have l1 : W' ≤ rorth β W := fun b hb => (mem_rorth β W b).2 fun a ha => hort a ha b hb
  have l2 : W ≤ rorth β.flip W' := fun a ha => (mem_rorth β.flip W' a).2 fun b hb => by
    rw [LinearMap.flip_apply]; exact hort a ha b hb
  constructor
  · exact (Submodule.eq_of_le_of_finrank_eq l1 (by omega)).symm
  · exact (Submodule.eq_of_le_of_finrank_eq l2 (by omega)).symm
end GlobalTheory.BlochKatoAnn
