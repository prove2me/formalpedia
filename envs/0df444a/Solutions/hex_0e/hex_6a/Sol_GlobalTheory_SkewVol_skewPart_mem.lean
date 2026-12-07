-- Prove2me | solution 1 for GlobalTheory.SkewVol.skewPart_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:06:16.595585+00:00
-- url     : https://prove2.me/submissions/15eeeaeb-4d2f-47ba-8e3d-70a3d3f6240c

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_90.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalDomainMassOneCocompactLattice
import Definitions.hex_4d.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompProjAnisotropicAnisotropicEmbedding
import Definitions.hex_46.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHaarCovolumeOneSkewHermitianAdelic
import Theorems.hex_29.hex_3c.Thm_GlobalTheory_AutFunCompare_adj_adj
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.cA_half



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.SkewVol
variable (D : D7) (ρ : ℕ)
variable {D ρ}
namespace GlobalTheory.SkewVol
theorem _root_.solution (x : Mx D ρ ρ) : skewPart D ρ x ∈ skewA D ρ := by
  rw [mem_skewA, skewPart, adj_smul, cA_half, adj_sub, adj_adj, ← smul_neg, neg_sub]
end GlobalTheory.SkewVol
