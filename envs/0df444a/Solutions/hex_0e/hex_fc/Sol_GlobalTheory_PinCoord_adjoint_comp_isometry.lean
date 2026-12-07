-- Prove2me | solution 1 for GlobalTheory.PinCoord.adjoint_comp_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:25:43.869477+00:00
-- url     : https://prove2.me/submissions/1be18696-217f-4640-9e45-1b990235d9cf

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_59.hex_50.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalvesFreeAndAdjoint
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel
import Definitions.hex_33.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataLevelForms
import Definitions.hex_be.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstEqInvChar
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_ac.hex_f7.Thm_GlobalTheory_CompRat_ConjIsometry_bar_bar
import Theorems.hex_23.hex_64.Thm_GlobalTheory_DatumInverseCharacter_bar_bar
import Theorems.hex_f2.hex_2a.Thm_GlobalTheory_DatumInverseCharacter_cHalf_mem
import Theorems.hex_a7.hex_52.Thm_GlobalTheory_DatumInverseCharacter_dvd_right
import Theorems.hex_dc.hex_87.Thm_GlobalTheory_DatumInverseCharacter_half_prod
import Theorems.hex_04.hex_ce.Thm_GlobalTheory_DatumInverseCharacter_mem_of_modN
import Theorems.hex_0d.hex_23.Thm_GlobalTheory_DatumInverseCharacter_modN_of_dvd
import Theorems.hex_01.hex_a1.Thm_GlobalTheory_HalfPairing_cHalf_spec
import Theorems.hex_f1.hex_43.Thm_GlobalTheory_HalfPairing_qRep_mk
import Theorems.hex_51.hex_78.Thm_GlobalTheory_HeckeTate_IsUnimod_adj
import Theorems.hex_6a.hex_6c.Thm_GlobalTheory_HeckeTate_bar_bar
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_0e.hex_5e.Thm_GlobalTheory_LevelFibre_mem_of_modN
import Theorems.hex_26.hex_ba.Thm_GlobalTheory_LevelIsometry_bar_bar
import Theorems.hex_b8.hex_4d.Thm_GlobalTheory_LevelIsometry_mem_of_modN
import Theorems.hex_d4.hex_69.Thm_GlobalTheory_LevelPairing_bar_bar
import Theorems.hex_0f.hex_6f.Thm_GlobalTheory_LevelPairing_dvd_right
import Theorems.hex_d2.hex_bd.Thm_GlobalTheory_Moduli_LevelAction_mem_of_modN
import Theorems.hex_b1.hex_93.Thm_GlobalTheory_NormOneChar_bar_bar
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_6a.hex_51.Thm_GlobalTheory_SimLift_modN_of_dvd
import Theorems.hex_2e.hex_7f.Thm_GlobalTheory_SimMb_bar_bar
import Theorems.hex_a6.hex_0d.Thm_GlobalTheory_SimMb_mem_of_modN
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4b.hex_3f.Thm_GlobalTheory_UnRep_StdInhab_bar_bar
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR.Datum
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.PinCoord
namespace GlobalTheory.PinCoord
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n), d.IsLev → ∀ (k : LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) (kst : LaJ Xo c d ≃ₗ[𝓞 E] LaJ Xo c d), (∀ u v : Dw.La, (d.pd : ℤ) ∣ Dw.EF (qRep (kst (Submodule.Quotient.mk u))) (cHalf H d.I • v) - Dw.EF u (cHalf H d.I • qRep (k (Submodule.Quotient.mk v)))) → ∀ f : Dw.La →ₗ[𝓞 E] Dw.La, (∀ x, (Submodule.Quotient.mk (f x) : LaI Xo c d) = k (Submodule.Quotient.mk x)) → (∀ x x', (d.pd : ℤ) ∣ Dw.EF (f x) (f x') - Dw.EF x x') → ∀ a : Dw.La, kst (Submodule.Quotient.mk (f a)) = (Submodule.Quotient.mk a : LaJ Xo c d) := by
  intro E _ _ _ H Dw l Xo c n d hd k kst hk f hf1 hf2 a
  obtain ⟨-, hM, -, hMb, hI, -⟩ := hd
  have hp := GlobalTheory.DatumInverseCharacter.half_prod hM hMb
  have hc := GlobalTheory.DatumInverseCharacter.cHalf_mem (H := H) d.I
  have hc1 := (GlobalTheory.HalfPairing.cHalf_spec (H := H) d.I hI).2
  have hN : d.pd ≠ 0 := by
    intro h
    have := d.l₂.three_le
    rw [hM, h] at this
    omega
  have hpd : (d.pd : 𝓞 E) ∈ d.I.map (H.bar : 𝓞 E →+* 𝓞 E) := by
    have : Ideal.span {(d.pd : 𝓞 E)} ≤ d.I.map (H.bar : 𝓞 E →+* 𝓞 E) := hp ▸ Ideal.mul_le_right
    exact this (Ideal.subset_span rfl)
  rw [← GlobalTheory.HalfPairing.qRep_mk (kst (Submodule.Quotient.mk (f a))), Submodule.Quotient.eq]
  set z := qRep (kst (Submodule.Quotient.mk (f a) : LaJ Xo c d)) with hz
  set t := cHalf H d.I with ht
  have hdiv : ∀ v, (d.pd : ℤ) ∣ Dw.EF (z - a) (t • v) := by
    intro v
    have h1 := hk (f a) v
    have h2 := GlobalTheory.DatumInverseCharacter.dvd_right Dw hp hc (f a)
      (w := qRep (k (Submodule.Quotient.mk v)) - f v) (by
        rw [← Submodule.Quotient.eq, GlobalTheory.HalfPairing.qRep_mk, hf1])
    have h3 := hf2 a (t • v)
    rw [map_smul] at h3
    rw [smul_sub, map_sub] at h2
    have := dvd_add (dvd_add h1 h2) h3
    rw [map_sub, LinearMap.sub_apply]
    rwa [sub_add_sub_cancel, sub_add_sub_cancel] at this
  have h4 : H.bar t • (z - a) ∈ (d.I.map (H.bar : 𝓞 E →+* 𝓞 E) • ⊤ : Submodule (𝓞 E) Dw.La) :=
    GlobalTheory.DatumInverseCharacter.mem_of_modN Dw hpd (GlobalTheory.DatumInverseCharacter.modN_of_dvd Dw (Nat.pos_of_ne_zero hN)
      fun q => by rw [Dw.adj, GlobalTheory.DatumInverseCharacter.bar_bar]; exact hdiv q)
  have h5 : (H.bar t - 1) • (z - a) ∈ (d.I.map (H.bar : 𝓞 E →+* 𝓞 E) • ⊤ : Submodule (𝓞 E) Dw.La) := by
    refine Submodule.smul_mem_smul ?_ trivial
    have := Ideal.mem_map_of_mem (H.bar : 𝓞 E →+* 𝓞 E) hc1
    rwa [map_sub, map_one] at this
  have := sub_mem h4 h5
  rwa [sub_smul, one_smul, sub_sub_cancel] at this
end GlobalTheory.PinCoord
