-- Prove2me | solution 1 for GlobalTheory.SchwartzMaj.maj_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:03:06.355844+00:00
-- url     : https://prove2.me/submissions/cbbbd1c4-3266-41df-9ec3-4c794fce0490

import Mathlib
import Definitions.hex_5c.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SchwartzBruhatMixedFamilies
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_71.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatIffMemAdelicMatrixSchwartzSpaceStatement
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_1e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatAdelicMatrixContinuousLeMajorant
import Theorems.hex_93.hex_2e.Thm_GlobalTheory_Unf_maj_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SchwartzMaj
variable {D : D7}
namespace GlobalTheory.SchwartzMaj
theorem _root_.solution (θ : InfFam D) {m n : ℕ} {K K' : Set (Mx D m n)} (h : K ⊆ K') (N : ℕ) (x : Mx D m n) :
    GlobalTheory.Unf.maj θ K N x ≤ GlobalTheory.Unf.maj θ K' N x := by
  by_cases hx : GlobalTheory.Unf.InBox K x
  · have hx' : GlobalTheory.Unf.InBox K' x := let ⟨k, hk, h0⟩ := hx; ⟨k, h hk, h0⟩
    unfold GlobalTheory.Unf.maj
    rw [if_pos hx, if_pos hx']
  · have h0 : GlobalTheory.Unf.maj θ K N x = 0 := by unfold GlobalTheory.Unf.maj; rw [if_neg hx]
    rw [h0]
    exact GlobalTheory.Unf.maj_nonneg θ K' N x
end GlobalTheory.SchwartzMaj
