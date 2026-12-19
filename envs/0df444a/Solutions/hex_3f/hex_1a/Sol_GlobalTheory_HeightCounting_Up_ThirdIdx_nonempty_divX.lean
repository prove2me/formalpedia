-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Up.ThirdIdx.nonempty_divX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T07:06:18.252389+00:00
-- url     : https://prove2.me/submissions/eec1798a-08b9-4b42-9262-32ae64879deb

import Mathlib
import Definitions.hex_cb.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HypothesesX
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_83.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistDataAgreeAcrossCoefficientsLocalized
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTied
import Definitions.hex_50.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndicesPairingLengthsVanishOffTwistedPlaces
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyFiniteTypeIndexOfRowsPos
import Definitions.hex_53.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigIdxFiniteTypesCOf
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Definitions.hex_99.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEigenReadThirdLocal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_d5.hex_ad.Thm_GlobalTheory_KeyHouse_nonempty_ringHom_complex
import Theorems.hex_7c.hex_b8.Thm_GlobalTheory_KeyRuleUnique_nonempty_ringHom_complex
import Theorems.hex_35.hex_f9.Thm_GlobalTheory_Mem_R3_MjModel_jM_metric_all_noEta
import Theorems.hex_24.hex_d2.Thm_GlobalTheory_Mem_R3_jM_basis_noEta
import Theorems.hex_93.hex_8a.Thm_GlobalTheory_Mem_R3_jM_lat_noEta
import Theorems.hex_f4.hex_8b.Thm_GlobalTheory_Mem_R3_mjH_good_noEta
import Theorems.hex_85.hex_e9.Thm_GlobalTheory_Mem_R3_mjLat_sub_noEta
import Theorems.hex_8d.hex_89.Thm_GlobalTheory_PointGeometry_exists_geo
import Theorems.hex_ce.hex_ca.Thm_GlobalTheory_WittFracComplex_nonempty_ringHom_complex
import Theorems.hex_7f.hex_52.Thm_GlobalTheory_nonempty_admissibleModel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 4000000
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.ThirdIdx
open Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Rows
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat3 D A3 Ks} {F : Face3 D A3}
  {cG : G0 R.Pg D.R.r ≃* G0g D.nd} {X0 : BaseLevelRowSide D} {Y : Read (A3 := A3) R.toRealDat F.lv2 X0}
namespace GlobalTheory.HeightCounting.Up.ThirdIdx
theorem _root_.solution (Z : RationalReadingWithoutCongruence R F X0 Y) (hP : Pins R F cG) (hH : Holds R F) : Nonempty (DivX D) := by
  obtain ⟨G, V, -⟩ := GlobalTheory.PointGeometry.exists_geo D.what₂.LL
  exact ⟨GlobalTheory.provisionalDivX D G V (fun p _ => (GlobalTheory.WittFracComplex.nonempty_ringHom_complex p).some)
    (fun p _ r => (GlobalTheory.nonempty_admissibleModel _ p _ (max r 2) 1 (by omega)).some) fun k =>
    ⟨mjH_noEta Z k, jM_noEta Z k, mjH_good_noEta Z hH k, jM_basis_noEta Z hH k, jM_lat_noEta Z hP hH k,
      mjLat_sub_noEta Z hP hH k, MjModel.jM_metric_all_noEta Z hH k⟩⟩
end GlobalTheory.HeightCounting.Up.ThirdIdx
