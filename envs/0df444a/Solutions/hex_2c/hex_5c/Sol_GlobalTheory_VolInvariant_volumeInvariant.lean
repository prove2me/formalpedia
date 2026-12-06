-- Prove2me | solution 1 for GlobalTheory.VolInvariant.volumeInvariant
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:40:44.215883+00:00
-- url     : https://prove2.me/submissions/c207fd45-2031-4df1-8d77-e76b1720f096

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_24.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianSpacesSameSignatureIsometricStatement
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDualStatement
import Definitions.hex_6d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenusStatement
import Definitions.hex_5a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianVolumeDependsOnlyOnFieldSignature
import Theorems.hex_e5.hex_d5.Thm_GlobalTheory_T_exists_finiteAdelicPoint_lattice_eq_selfDual
import Theorems.hex_14.hex_c7.Thm_GlobalTheory_T_gaugeVolume_eq_of_semilinear_isometry_genus
import Theorems.hex_87.hex_df.Thm_GlobalTheory_VolInvariant_exists_isometry
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_VolInvariant_hasSignature_all
import Theorems.hex_3d.hex_82.Thm_GlobalTheory_VolInvariant_hform_eq
import Theorems.hex_d1.hex_4d.Thm_GlobalTheory_VolInvariant_rank_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.VolInvariant
theorem solution : VolumeInvariant := by
  rintro I I' p q ⟨e, he⟩ h h' c μf _ _ c' μf' _ _ hc hc'
  have hn : I'.n = I.n := (rank_eq I' h').trans (rank_eq I h).symm
  obtain ⟨A, Λ, hA, hΛ, hd, hmem⟩ := exists_isometry I.cm.cmUnram e he hn I.J I'.J I.J_herm I'.J_herm
    I.J_det I'.J_det I.L ⟨I.L_fg, I.L_span⟩ (by simpa only [hform_eq] using I.L_dual)
    I'.L ⟨I'.L_fg, I'.L_span⟩ (by simpa only [hform_eq] using I'.L_dual)
    (hasSignature_all I h) (hasSignature_all I' h')
  obtain ⟨xf, hx⟩ := GlobalTheory.T.exists_finiteAdelicPoint_lattice_eq_selfDual I Λ hΛ (by simpa only [hform_eq] using hd)
  exact GlobalTheory.T.gaugeVolume_eq_of_semilinear_isometry_genus I I' e A xf he hn hA (hx ▸ hmem) c μf c' μf' hc hc'
