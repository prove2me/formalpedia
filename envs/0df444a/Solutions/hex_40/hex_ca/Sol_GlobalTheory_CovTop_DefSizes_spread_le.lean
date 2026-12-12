-- Prove2me | solution 1 for GlobalTheory.CovTop.DefSizes.spread_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:45:27.975714+00:00
-- url     : https://prove2.me/submissions/d2b8cf64-4250-46f1-9055-1662941f1888

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_03.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHolds
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostBoundHolds
import Definitions.hex_5b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylDimFormulaDualityBoundStatement
import Definitions.hex_eb.hex_e3.Def_Formalism_SharpRestriction_Divisibility_HookProducts_Compl3Record
import Definitions.hex_fd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDimensionLogBound
import Theorems.hex_ac.hex_b3.Thm_GlobalTheory_CovTop_DefSizes_spread_range_le
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_14.hex_c7.Thm_Formalism_MainNotions_DIV_Inh_exists_tau
import Theorems.hex_d8.hex_af.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGA_exists_tau
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_2b.hex_b1.Thm_GlobalTheory_CovTop_WtShape_anchor_real
import Theorems.hex_a1.hex_61.Thm_GlobalTheory_CovTop_WtShape_exists_tau
import Theorems.hex_5e.hex_89.Thm_GlobalTheory_CovTop_WtShape_laOf_real
import Theorems.hex_ad.hex_00.Thm_GlobalTheory_CurveLattice_exists_tau
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.DefPt GlobalTheory.FlatLine
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.DefSizes
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y0 : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ} (p : PtAt ex Csz) (i : Fin D.R.m)
namespace GlobalTheory.CovTop.DefSizes
theorem _root_.solution {PP A : ℝ} (hW : WtNum p i PP) (hH : HostNum D L PP A 1) (hS : SizesAt L) (τ : Psi p.T.Q.H) :
    ∑ k, |(laOf (dat p i) (wtA (p.κ i)) (p.κ i).n τ k : ℝ) - (anchor (dat p i) (wtA (p.κ i)) (p.κ i).n (D.R.k - 1) τ : ℝ)| ≤
      10 * D.R.m * L.sc.b := by
  obtain ⟨t, ht⟩ := WtShape.exists_tau p τ
  have e3 : (dat p i).p + (dat p i).q = D.R.r := hW.sig.2.2
  have hsum : ∑ k, |(laOf (dat p i) (wtA (p.κ i)) (p.κ i).n τ k : ℝ) -
      (anchor (dat p i) (wtA (p.κ i)) (p.κ i).n (D.R.k - 1) τ : ℝ)| =
      ∑ n ∈ Finset.range ((dat p i).p + (dat p i).q),
        |WtShape.entR D i t n - WtShape.entR D i t (D.R.k - 1 - 1)| := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => |WtShape.entR D i t n - WtShape.entR D i t (D.R.k - 1 - 1)|)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [WtShape.laOf_real p i τ t ht, WtShape.anchor_real p i τ t ht]
  rw [hsum, e3]
  exact spread_range_le p i hW hH hS τ t ht
end GlobalTheory.CovTop.DefSizes
