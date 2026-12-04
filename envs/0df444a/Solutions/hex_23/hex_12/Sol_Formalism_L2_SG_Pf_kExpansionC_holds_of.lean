-- Prove2me | solution 1 for Formalism.L2.SG.Pf.kExpansionC_holds_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:59:36.829252+00:00
-- url     : https://prove2.me/submissions/4bb81091-a3aa-4629-a55d-7157fe4e0094

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_3d.hex_f2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FoldUnfold
import Definitions.hex_3b.hex_a0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FoldDCUnfold
import Definitions.hex_fa.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ComplexDoubleCosets_ComplexDoubleCoset
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_92.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinal
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Theorems.hex_17.hex_65.Thm_Formalism_L2_SG_Pf_Slab_double_coset_single_unfolding
import Theorems.hex_11.hex_aa.Thm_Formalism_L2_SG_Pf_Slab_slabFD_of
import Theorems.hex_5f.hex_5e.Thm_Formalism_L2_SG_Pf_Slab_exists_doubleTransversal
import Theorems.hex_54.hex_8a.Thm_Formalism_L2_SG_Pf_Slab_exists_NOcol_fund
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_89.hex_2b.Thm_Formalism_L2_SG_Pf_exists_fund_srat_holds
import Theorems.hex_f7.hex_ae.Thm_Formalism_L2_SG_Pf_exists_isFund
import Theorems.hex_73.hex_b3.Thm_Formalism_L2_SG_Pf_phWellDef_holds
import Theorems.hex_de.hex_58.Thm_Formalism_L2_SG_PoincareInHH_Cut_foldReadyX_holds
import Theorems.hex_af.hex_e4.Thm_Formalism_L2_SG_PoincareSeriesSquareIntegrable_mem_stab
import Theorems.hex_d4.hex_f4.Thm_Formalism_L2_SG_TermOp_KExpCut_kExpansion_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
  Formalism.L2.SG.Pf.Slab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hSC : SlabCoverC) (hRG : RegroupC)
    (hNeat : ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u : D.what₂.Word), NeatKu X u Y.hK)
    (hFB : ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D), FundBridge X)
    (hPM : ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter), PserMeas X u hK) :
    KExpansionC := by
  intro D X Y u u' hOK hOK' hin hin' hFE hOI hOF hAW hA
  have : SigmaFinite (Formalism.L2.SG.ProjRows.muInf X.B.I) := inferInstance
  have hKL : X.LevelSubgroupNormalized := Formalism.L2.SG.Closed.level_subgroup_properties X
  have hR : FoldReadyX X := foldReadyX_holds X
  have : SecondCountableTopology X.B.I.GA := hR.2.1
  have : BorelSpace X.B.I.GA := hR.2.2.2.1
  have hdisc : DiscreteTopology (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) := hR.2.2.2.2
  obtain ⟨R, hRt⟩ := exists_doubleTransversal (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (Srat X u) (Srat X u')
    inf_le_left inf_le_left
  have hsd : ∀ r : X.B.I.GA, DiscreteTopology (stab (Srat X u) (Srat X u') r) := fun r =>
    DiscreteTopology.of_subset hdisc (fun y hy => (inf_le_left : Srat X u ≤ _) ((mem_stab _ _ _ _).1 hy).1)
  have hFex : ∀ r : X.B.I.GA, ∃ F : Set X.B.I.GA,
      IsFundamentalDomain (stab (Srat X u) (Srat X u') r) F (X.B.I.muA X.B.μf) := fun r => by
    have := hsd r
    obtain ⟨F, -, hF⟩ := exists_isFund (stab (Srat X u) (Srat X u') r)
    exact ⟨F, hF _⟩
  choose Fs hFs using hFex
  obtain ⟨FS, -, hFS⟩ := exists_fund_srat_holds X u
  choose Ωs hΩs using exists_NOcol_fund Y u
  have hWD : PhWellDef X u Y.hK := phWellDef_holds X u
  have hWD' : PhWellDef X u' Y.hK := phWellDef_holds X u'
  exact kExpansion_of_steps Y.TR (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') Y.hK hKL hR (hFB D X) hOK hOK' hin hin'
    (Y.Dt u) (Y.Dt u') (Y.reps u) (Y.reps u') R hRt Fs (fun r _ => hFs r) FS (hFS _) Ωs hΩs hWD hWD'
    (hPM D X u' Y.hK) hA double_coset_single_unfolding
    (slabFD_of (F0 := X.Fu u) (Y.cs u) Y.hK hKL hR (fun Ωs' hΩ' => hSC D X Y u Ωs' hKL (hNeat D X Y u) hΩ'))
    (hRG D X Y u u' hKL hOK hOK' hin hin' hFE hOI hOF hAW hA)
end Formalism.L2.SG.Pf
