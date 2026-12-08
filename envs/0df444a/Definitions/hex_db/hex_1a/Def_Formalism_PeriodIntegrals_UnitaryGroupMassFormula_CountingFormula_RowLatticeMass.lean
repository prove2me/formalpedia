-- Prove2me | Definitions.hex_db.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowLatticeMass
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowLatticeMass
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T05:50:51.059526+00:00
-- url     : https://prove2.me/theorems/db1a32ef-f548-5a45-a2bf-942067f30f93
-- title:
--   Row Lattice Mass
-- statement:
--   Definitions and structural lemmas for Row Lattice Mass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowLatticeMass.lean

import Mathlib
import Definitions.hex_b3.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GluedExists
import Definitions.hex_d1.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowsMassOfParts
import Definitions.hex_eb.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_AnisotropicComplementDefinite
import Definitions.hex_cb.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowLatticeMassHolds
import Definitions.hex_30.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowSurjective
import Definitions.hex_24.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabilizerSymmMapsOrthogonal
import Definitions.hex_84.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassHolds
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_c1.hex_fc.Thm_Formalism_L2_SG_Pf_Cnt_field_dictionary_holds
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_06.hex_d6.Thm_P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gmap_one__d26787b91f31
import Theorems.hex_e6.hex_3a.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_GluedLatticeMass_glued_exists
import Theorems.hex_77.hex_3d.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_GluedLatticeMass_glued_lattice_mass_formula
import Theorems.hex_6f.hex_d8.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_OrbitSumPf_one_mem_hz
import Theorems.hex_fb.hex_54.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowMPf_Mof_isLattice
import Theorems.hex_0a.hex_50.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowMPf_Mof_unimod
import Theorems.hex_c7.hex_4f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowMPf_row_lattice_mass_holds
import Theorems.hex_69.hex_97.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowWeightPf_row_weight_formula
import Theorems.hex_71.hex_1c.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_anisotropic_complement_definite
import Theorems.hex_43.hex_9c.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hWb_isSymm
import Theorems.hex_2f.hex_11.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hWb_zbar
import Theorems.hex_ff.hex_e6.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_one_mem_hz
import Theorems.hex_9a.hex_09.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_one_mem_stabF
import Theorems.hex_9b.hex_59.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_row_class_holds
import Theorems.hex_88.hex_a1.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_row_lattice_mass_holds
import Theorems.hex_89.hex_04.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_row_surjective
import Theorems.hex_0a.hex_8e.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_row_weight_formula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.Cnt
open Classical
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram] in
theorem row_lattice_mass : RowsMass := by
  intro D u u' _ F0 what₂ hrows
  obtain ⟨hK, hF, -⟩ := field_dictionary_holds D
  obtain ⟨hd, hk⟩ := anisotropic_complement_definite D u F0
  have hGH : GlueHyp D.host.E D.host.F (hWb D F0) (zbar D F0) (D.mem u).A.T :=
    ⟨hK, hF, hWb_isSymm D F0, hWb_zbar D F0, (D.mem u).A.T_prime.pos, hd⟩
  have hrl : ∀ Λ ∈ what₂, IsRowLat D F0 Λ := hrows.1
  have hinj : Set.InjOn (Mof D F0) (what₂ : Set (Submodule (𝓞 D.host.E) (VS D).V)) := by
    intro Λ₁ h₁ Λ₂ h₂ he
    obtain ⟨γ, hγ, hγe⟩ := (row_class_holds D u F0 Λ₁ Λ₂ (hrl Λ₁ h₁) (hrl Λ₂ h₂)).2
      ⟨1, one_mem_hz D _ _, by rw [gmap_one' D, he]⟩
    obtain ⟨Λ', _, hu⟩ := hrows.2 Λ₂ (hrl Λ₂ h₂)
    have e1 := hu Λ₁ ⟨h₁, γ, hγ, hγe⟩
    have e2 := hu Λ₂ ⟨h₂, 1, one_mem_stabF D F0, gmap_one' D Λ₂⟩
    rw [e1, e2]
  have hreps : IsHzReps (hWb D F0) (zbar D F0) (what₂.image (Mof D F0)) := by
    refine ⟨fun M hM => ?_, fun M hM => ?_⟩
    · obtain ⟨Λ, hΛ, rfl⟩ := Finset.mem_image.1 hM
      exact row_lattice_mass_holds D u F0 Λ (hrl Λ hΛ)
    · obtain ⟨Λ, hΛ, rfl⟩ := row_surjective D u F0 M hM
      obtain ⟨Λ', ⟨hΛ'm, γ, hγ, hγΛ'⟩, hu⟩ := hrows.2 Λ hΛ
      obtain ⟨σ, hσ, hσM⟩ := (row_class_holds D u F0 Λ' Λ (hrl Λ' hΛ'm) hΛ).1 ⟨γ, hγ, hγΛ'⟩
      refine ⟨Mof D F0 Λ', ⟨Finset.mem_image_of_mem _ hΛ'm, σ, hσ, hσM⟩, ?_⟩
      rintro M'' ⟨hM'', σ', hσ', hσ'M⟩
      obtain ⟨Λ'', hΛ''m, rfl⟩ := Finset.mem_image.1 hM''
      obtain ⟨γ'', hγ'', hγ''Λ⟩ := (row_class_holds D u F0 Λ'' Λ (hrl Λ'' hΛ''m) hΛ).2 ⟨σ', hσ', hσ'M⟩
      rw [hu Λ'' ⟨hΛ''m, γ'', hγ'', hγ''Λ⟩]
  have hk2 : 2 ≤ finrank D.host.E (wPerp (hWb D F0) (zbar D F0)) := by
    rw [hk]
    have := D.R.m_add_three_le_k
    omega
  have hne : ∃ M, IsGlueLat (hWb D F0) (zbar D F0) M :=
    GluedLatticeMass.glued_exists hGH hk2 ⟨Mof D F0 (VS D).L0, RowMPf.Mof_isLattice D F0 _ (VS D).standardTuple_isLattice,
      RowMPf.Mof_unimod D F0 _ (VS D).standardTuple_isLattice (VS D).baseLattice_isUnimodular⟩
  have e := GluedLatticeMass.glued_lattice_mass_formula hGH (by omega) hne hreps
  rw [hk] at e
  rw [← e, Finset.sum_image hinj]
  unfold Formalism.MainNotions.S.Cnt.massRows
  refine Finset.sum_congr rfl fun Λ hΛ => ?_
  unfold wRow
  rw [row_weight_formula D u F0 Λ (hrl Λ hΛ)]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram] in
example : Formalism.L2.SG.Pf.Cnt.RowsMass := PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.row_lattice_mass


