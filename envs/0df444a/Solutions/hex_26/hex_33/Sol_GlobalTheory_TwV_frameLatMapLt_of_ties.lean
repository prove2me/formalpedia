-- Prove2me | solution 1 for GlobalTheory.TwV.frameLatMapLt_of_ties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T23:21:31.241714+00:00
-- url     : https://prove2.me/submissions/3f67d822-9345-4044-b6b1-f70781a935ae

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_9a.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaSeriesDataHypothesesBelowMaximalLevel
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_52.hex_8b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_MovDXiAtRecStep
import Definitions.hex_a5.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_LocalClassDataOfTrivialStabilizers
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_5a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocBasisMaps
import Definitions.hex_2a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StdHNatsmulRight
import Definitions.hex_4b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLocSpOfNatCastSmulMem
import Definitions.hex_59.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitNatCastOfCoprimeLocal
import Definitions.hex_d9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalLocalBasesCarryWittLattices
import Theorems.hex_34.hex_14.Thm_P2M_GlobalTheory_TwV_FrameLat_colSpan_mul__39193b49f162
import Theorems.hex_8c.hex_92.Thm_P2M_GlobalTheory_TwV_FrameLat_latMap_pair__f92d0a645516
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_df.hex_f5.Thm_Formalism_L2_G_Pend_repOf_lat
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd
import Theorems.hex_fa.hex_09.Thm_GlobalTheory_TwV_YYMaps_locBasis_maps
import Theorems.hex_87.hex_b3.Thm_GlobalTheory_TwV_natCast_isUnit_localRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory.TwV.FrameLat
namespace GlobalTheory.TwV
theorem _root_.solution : ∀ {p : ℕ} [Fact p.Prime] (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (D : D7) (fd : FData X D) (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v), (∀ a ∈ (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E), ∃ s : ℕ, Nat.Coprime s p ∧ (s : D.host.E) * a ∈ (algebraMap (𝓞 D.host.E) D.host.E).range) → (∀ j < X.mm, ∀ (La : X.Lt j) (La' : X.Lt (j + 1)), (X.Pj j).IsLatTup La.2 → (X.Pj (j + 1)).IsLatTup La'.2 → TaylorLogMetric.admitted D _ _ (fd.kerN j La) (fd.kerN (j + 1) La') ∧ ∀ v, locSp (X.G.P.W v) (ρ v) (fd.kerN j La) = (X.latAt v j La.2).map (((fd.frM j La v).mulVecLin).restrictScalars (X.G.P.W v)) ∧ locSp (X.G.P.W v) (ρ v) (fd.kerN (j + 1) La') = (X.latAt v (j + 1) La'.2).map (((fd.frM (j + 1) La' v).mulVecLin).restrictScalars (X.G.P.W v))) → Lt.FrameLatMapLt X fd.frM hfin D (fun j La _ => fd.kerN j La) (fun j _ La' => fd.kerN (j + 1) La') ρ := by
  intro p _ X _ hfin D fd ρ hA hT
  intro j hj L0 hL0 La' hLa' φ r b hb _ i v
  have hL0' : (X.Pj j).IsLatTup L0.2 := Formalism.L2.G.Pend.repOf_lat X.Lv hfin j L0 hL0
  obtain ⟨hAd, hK⟩ := hT j hj L0 La' hL0' hLa'
  obtain ⟨hK1, hK2⟩ := hK v
  refine latMap_pair' D (X.G.P.W v) (ρ v) (natCast_isUnit_localRing X v) (Formalism.L2.KerInert.RepFrame.Gm X fd.frM φ v)
    (Formalism.L2.KerInert.RepFrame.Gp X fd.frM φ v) ?_ ?_ (b i)
    (GlobalTheory.TwV.YYMaps.locBasis_maps D p hA _ _ b hb i) hAd.2.2.1 hAd.2.2.2
  · rw [hK1]
    unfold Formalism.L2.KerInert.RepFrame.Gm
    rw [colSpan_mul', ← φ.hg v]
  · rw [hK2]
    unfold Formalism.L2.KerInert.RepFrame.Gp
    rw [colSpan_mul', ← φ.hg' v]
end GlobalTheory.TwV
