-- Prove2me | solution 2 for GlobalTheory.RowShape.sum_three
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:37:46.039029+00:00
-- url     : https://prove2.me/submissions/39a9835b-026c-4271-a9e8-31aa16ea55eb

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_62.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TiltSc
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilDatumAnisotropicKernelPair
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Definitions.hex_e6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealLineOfPeriodsOnLine
import Definitions.hex_8b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowMovedLatticeSplitsBesselLargeDepth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RowShape
variable {D : D7}
open GlobalTheory.SeeSaw.SplitLat
theorem _root_.solution {M : Type*} [AddCommMonoid M] {c σ : ℕ} (h : c = 2 * σ + 1) (f : Fin c → M) :
    ∑ p, f p = ∑ i : Fin σ, f (Fin.castLE (by omega) i) + f ⟨σ, by omega⟩ +
      ∑ i : Fin σ, f (Fin.castLE (by omega) i).rev := by
  subst h
  set g : ℕ → M := fun k => if hk : k < 2 * σ + 1 then f ⟨k, hk⟩ else 0 with hg
  have hgf : ∀ p : Fin (2 * σ + 1), f p = g p.val := by
    intro p
    show f p = if hk : p.val < 2 * σ + 1 then f ⟨p.val, hk⟩ else 0
    rw [dif_pos p.isLt]
  have e1 : ∑ p, f p = ∑ k ∈ Finset.range (2 * σ + 1), g k := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl (fun p _ => hgf p)
  have e2 : ∑ i : Fin σ, f (Fin.castLE (by omega) i) = ∑ k ∈ Finset.range σ, g k := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl (fun i _ => hgf _)
  have e3 : ∑ i : Fin σ, f (Fin.castLE (by omega) i).rev = ∑ k ∈ Finset.range σ, g (2 * σ - k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => g (2 * σ - k))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hgf]; congr 1; simp only [Fin.val_rev, Fin.coe_castLE]; omega
  have e4 : f ⟨σ, by omega⟩ = g σ := hgf _
  rw [e1, e2, e3, e4]
  have hsplit : 2 * σ + 1 = σ + 1 + σ := by ring
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  congr 1; omega
