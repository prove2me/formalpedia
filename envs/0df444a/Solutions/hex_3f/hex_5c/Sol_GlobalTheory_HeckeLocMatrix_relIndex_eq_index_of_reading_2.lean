-- Prove2me | solution 2 for GlobalTheory.HeckeLocMatrix.relIndex_eq_index_of_reading
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:48:05.393507+00:00
-- url     : https://prove2.me/submissions/dd36cab0-7f98-45b8-bce3-bda9810665c2

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHeckeDoubleCosetCardGaussBinom
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_7e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneSubIdempotentSmulMemCompletionPrimeMul
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalHeckeMatrixIntermediateLattice
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
open IsDedekindDomain Formalism.L2.NTheta
open scoped Matrix
open GlobalTheory GlobalTheory.HeckeLocMatrix
open Formalism.L2.Theta
open scoped TensorProduct
namespace GlobalTheory.HeckeLocMatrix
theorem _root_.solution {G H : Type} [AddCommGroup G] [AddCommGroup H] {Λ M : AddSubgroup G}
    (Ψ : Λ →+ H) (R : AddSubgroup H) (hmem : ∀ x : Λ, (x : G) ∈ M ↔ Ψ x ∈ R)
    (hsurj : ∀ b : H, ∃ x : Λ, b - Ψ x ∈ R) : M.relIndex Λ = R.index := by
  have h1 : M.addSubgroupOf Λ = R.comap Ψ := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_comap, hmem]
  have h2 : Ψ.range ⊔ R = ⊤ := by
    rw [eq_top_iff]
    intro b _
    obtain ⟨x, hx⟩ := hsurj b
    have : b = Ψ x + (b - Ψ x) := by abel
    rw [this]
    exact add_mem (AddSubgroup.mem_sup_left ⟨x, rfl⟩) (AddSubgroup.mem_sup_right hx)
  rw [AddSubgroup.relIndex, h1, AddSubgroup.index_comap, ← AddSubgroup.relIndex_sup_right, h2,
    AddSubgroup.relIndex_top_right]
end GlobalTheory.HeckeLocMatrix
