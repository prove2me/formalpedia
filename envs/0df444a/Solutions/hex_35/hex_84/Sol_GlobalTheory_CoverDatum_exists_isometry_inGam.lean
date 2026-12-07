-- Prove2me | solution 1 for GlobalTheory.CoverDatum.exists_isometry_inGam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:15.267652+00:00
-- url     : https://prove2.me/submissions/e9440ea0-8d0a-4f47-8033-8e44e00ff95a

import Mathlib
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Definitions.hex_33.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataLevelForms
import Definitions.hex_f0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesSixth
import Definitions.hex_72.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSimInducing
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_b2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryInGam
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_09.hex_b4.Thm_GlobalTheory_CoverCharacter_exists_sim_inducing
import Theorems.hex_04.hex_ce.Thm_GlobalTheory_DatumInverseCharacter_mem_of_modN
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_bc.hex_10.Thm_GlobalTheory_LevStab_map_mem_smul_top
import Theorems.hex_0e.hex_5e.Thm_GlobalTheory_LevelFibre_mem_of_modN
import Theorems.hex_f2.hex_0c.Thm_GlobalTheory_LevelIsometry_exists_isometry_inducing
import Theorems.hex_b8.hex_4d.Thm_GlobalTheory_LevelIsometry_mem_of_modN
import Theorems.hex_5c.hex_f3.Thm_GlobalTheory_LevelQuotUnram_natCast_mem_Mb
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_d2.hex_bd.Thm_GlobalTheory_Moduli_LevelAction_mem_of_modN
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_25.hex_6b.Thm_GlobalTheory_PinnedClassSum_natCast_mem_Mb
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_a6.hex_0d.Thm_GlobalTheory_SimMb_mem_of_modN
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverDatum
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.Datum
open scoped TensorProduct Matrix
open GlobalTheory.GeoLevel GlobalTheory.DatumInverseCharacter GlobalTheory.PinnedClassSum Formalism.L2.Host
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CoverDatum
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n) (hd : d.IsLev)
    (hA : d.l₂.A = 1) (hpq : 1 ≤ Dw.p + Dw.q) (k : LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) :
    ∃ s : Sim Dw, (∀ n, s.ν n = 1) ∧ s.InGam l d.l₂ ∧
      ∀ a, (Submodule.Quotient.mk (s.f d.l₂.M a) : LaI Xo c d) = k (Submodule.Quotient.mk a) := by
  obtain ⟨hdv, hM, hp, hI, -⟩ := hd
  obtain ⟨g, hg, hk⟩ := GlobalTheory.CoverCharacter.exists_sim_inducing Dw hpq l d.l₂ d.pd d.I hdv hM hp hI hA k
  have hM₂ : 0 < d.l₂.M := by have := d.l₂.three_le; omega
  have hM0 : 0 < l.M := by have := l.three_le; omega
  have hpd : 0 < d.pd := Nat.pos_of_ne_zero fun e => by rw [hM, e] at hM₂; omega
  obtain ⟨g', hg'⟩ := g.inv d.l₂.M hM₂
  have hmap : ∀ f : Dw.La →ₗ[𝓞 E] Dw.La, (d.l₂.Mb • ⊤ : Submodule (𝓞 E) Dw.La) ≤ (d.l₂.Mb • ⊤ : Submodule (𝓞 E) Dw.La).comap f :=
    fun f a ha => GlobalTheory.LevStab.map_mem_smul_top _ f ha
  let σ : LevQ Dw d.l₂ ≃ₗ[𝓞 E] LevQ Dw d.l₂ := LinearEquiv.ofLinear (Submodule.mapQ _ _ (g.f d.l₂.M) (hmap _))
    (Submodule.mapQ _ _ g' (hmap _))
    (LinearMap.ext fun q => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact (Submodule.Quotient.eq _).2 (mem_of_modN Dw (natCast_mem_Mb _) (hg' a).2))
    (LinearMap.ext fun q => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact (Submodule.Quotient.eq _).2 (mem_of_modN Dw (natCast_mem_Mb _) (hg' a).1))
  obtain ⟨s, hν, hs, -⟩ := GlobalTheory.LevelIsometry.exists_isometry_inducing E H Dw d.l₂ σ
  have hs' : ∀ a, s.f d.l₂.M a - g.f d.l₂.M a ∈ (d.l₂.Mb • ⊤ : Submodule (𝓞 E) Dw.La) := fun a =>
    (Submodule.Quotient.eq _).1 (hs a)
  have hA1 : l.A = 1 := Nat.dvd_one.1 (hA ▸ hdv.2.2)
  refine ⟨s, hν, ⟨by rw [hν, sub_self]; exact dvd_zero _, fun a => ?_, fun a => ⟨s.f l.A a - a, by rw [hA1, one_smul]⟩⟩,
    fun a => ?_⟩
  · have h1 := mem_of_modN Dw (natCast_mem_Mb l) (s.tower l.M d.pd hM0 hpd a)
    have h2 := mem_of_modN Dw (natCast_mem_Mb l) (g.tower l.M d.pd hM0 hpd a)
    rw [← hM] at h1 h2
    have h3 := add_mem (add_mem (sub_mem (Submodule.smul_mono_left hdv.2.1 (hs' a)) h1) h2) (hg.2.1 a)
    convert h3 using 1
    abel
  · rw [← hk, Submodule.Quotient.eq]
    exact Submodule.smul_mono_left (hI.le.trans Ideal.mul_le_right) (hs' a)
end GlobalTheory.CoverDatum
