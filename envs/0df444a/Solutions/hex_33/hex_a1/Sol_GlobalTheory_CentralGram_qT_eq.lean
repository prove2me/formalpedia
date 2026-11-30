-- Prove2me | solution 1 for GlobalTheory.CentralGram.qT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:03:44.583641+00:00
-- url     : https://prove2.me/submissions/a86c159c-48ad-4b18-aa7d-bbcbe258e03a

import Mathlib
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_57.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelCentralTermsGramIdentities
import Theorems.hex_3a.hex_f6.Thm_GlobalTheory_CentralGram_trace_cycle_smul
import Theorems.hex_a8.hex_a0.Thm_GlobalTheory_CentralGram_move_sub
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_f2.Thm_GlobalTheory_MixModel_HypDec_incAdj_apply
import Theorems.hex_6d.hex_49.Thm_GlobalTheory_MixModel_HypDec_nC_inv
import Theorems.hex_34.hex_cd.Thm_GlobalTheory_MixModel_HypDec_nC_jY
import Theorems.hex_68.hex_02.Thm_GlobalTheory_MixModel_HypDec_symplO_incX_incAdj
import Theorems.hex_8f.hex_ae.Thm_GlobalTheory_MixModel_symplOH_skew


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CentralGram
variable {D : D7}
namespace GlobalTheory.CentralGram
theorem _root_.solution (S : HSp D) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (c : skewA D ρ) (y : Mx D S.rank ρ) :
    d.qT S c y = -(algebraMap D.host.F (AF D.host.F) (1 / 2) *
      Algebra.trace (AF D.host.F) (AE D) ((incA D D.host.xi0⁻¹ • (adj y ⬝ (gA S ⬝ y))) ⬝ c.1).trace) := by
  have h1 : mt T (d.nC c)⁻¹ ⬝ d.jY = d.jY + d.jX ⬝ (-c.1) := by
    rw [d.nC_inv]; exact d.nC_jY (-c)
  have h2 : incA D (-D.host.xi0⁻¹) = -incA D D.host.xi0⁻¹ := RingHom.map_neg _ _
  have h : mt T (d.nC c)⁻¹ ⬝ d.incAdj S y - d.incAdj S y =
      d.incX S (incA D D.host.xi0⁻¹ • (c.1 ⬝ (adj y ⬝ gA S))) := by
    rw [HypDec.incAdj_apply, HypDec.incY_apply, HypDec.incX_apply, h2]
    exact move_sub h1 _ _
  rw [HypDec.qT, h, symplOH_skew, symplOH, HypDec.symplO_incX_incAdj, trace_cycle_smul]
end GlobalTheory.CentralGram
