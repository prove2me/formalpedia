-- Prove2me | solution 1 for GlobalTheory.IdeleCovolume.exists_compact_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:02:39.313828+00:00
-- url     : https://prove2.me/submissions/c31a538f-7b0a-424e-b3f6-c593374f824d

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_67.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitOfSumEqZero
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Theorems.hex_87.hex_73.Thm_GlobalTheory_IdeleCovolume_exists_bound_log
import Theorems.hex_3f.hex_02.Thm_GlobalTheory_IdeleCovolume_isCompact_units
import Theorems.hex_05.hex_ab.Thm_GlobalTheory_IdeleCovolume_pInf_eIdele
import Theorems.hex_7b.hex_fa.Thm_GlobalTheory_IdeleCovolume_pFin_eIdele
import Theorems.hex_26.hex_89.Thm_GlobalTheory_IdeleCovolume_isCompact_box
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_7f.hex_36.Thm_GlobalTheory_CuspRep_pInf_algebraMap
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open GlobalTheory GlobalTheory.IdeleCovolume
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.IdeleCovolume
theorem _root_.solution : ∃ K : Set (Ad E)ˣ, IsCompact K ∧ ∀ a ∈ GlobalTheory.Mem.Chr.unitIdl E,
    ∃ (k : Eˣ) (n : ℤ), diag E k * eIdele E ^ n * a ∈ K := by
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField E
  obtain ⟨R, hR⟩ := exists_bound_log E
  refine ⟨_, isCompact_units (isCompact_box E (Real.exp R)), fun a ha => ?_⟩
  obtain ⟨u, n, hu⟩ := hR fun w => Real.log ‖pInf E (a : Ad E) w‖
  let k : Eˣ := Units.map (algebraMap (𝓞 E) E).toMonoidHom u
  refine ⟨k, n, ?_⟩
  have hk : diag E k ∈ GlobalTheory.Mem.Chr.unitIdl E := fun v => by
    have h1 : ∀ z : (𝓞 E)ˣ, Valued.v (pFin E (diag E (Units.map (algebraMap (𝓞 E) E).toMonoidHom z) : Ad E) v) ≤ 1 :=
      fun z => HeightOneSpectrum.coe_mem_adicCompletionIntegers v (z : 𝓞 E)
    have h2 := h1 u⁻¹
    rw [map_inv, map_inv] at h2
    have e : pFin E (diag E k : Ad E) v * pFin E (((diag E k)⁻¹ : (Ad E)ˣ) : Ad E) v = 1 :=
      congrArg (fun a : Ad E => a.2 v) (diag E k).mul_inv
    have e' := congrArg Valued.v e
    rw [map_mul, map_one] at e'
    exact eq_one_of_one_le_mul_left (h1 u) h2 e'.ge
  have he : eIdele E ∈ GlobalTheory.Mem.Chr.unitIdl E := fun v => by
    change Valued.v (pFin E (eIdele E : Ad E) v) = 1
    rw [pFin_eIdele]
    exact map_one _
  have hmem : diag E k * eIdele E ^ n * a ∈ GlobalTheory.Mem.Chr.unitIdl E := mul_mem (mul_mem hk (zpow_mem he n)) ha
  let N : InfinitePlace E → ((Ad E)ˣ →* ℝ) := fun w =>
    ((normHom (α := ℂ)).toMonoidHom.comp
      (((Pi.evalRingHom (fun _ : InfinitePlace E => ℂ) w).comp (pInf E)).toMonoidHom)).comp (Units.coeHom _)
  have hN : ∀ w x, N w x = ‖pInf E (x : Ad E) w‖ := fun _ _ => rfl
  have hpos : ∀ w x, 0 < N w x := fun w x =>
    lt_of_le_of_ne (hN w x ▸ norm_nonneg _) ((Group.isUnit x).map (N w)).ne_zero.symm
  have hlog : ∀ w, |Real.log (N w (diag E k * eIdele E ^ n * a))| ≤ R := fun w => by
    have h1 : N w (diag E k) = w (u : E) := by
      rw [hN]
      change ‖pInf E (algebraMap E (Ad E) (u : E)) w‖ = _
      rw [pInf_algebraMap, InfinitePlace.norm_embedding_eq]
    have h2 : Real.log (N w (eIdele E)) = 1 := by
      rw [hN, pInf_eIdele, Complex.norm_exp, Real.log_exp, Complex.one_re]
    rw [map_mul, map_mul, Real.log_mul (mul_pos (hpos _ _) (hpos _ _)).ne' (hpos _ _).ne',
      Real.log_mul (hpos _ _).ne' (hpos _ _).ne', map_zpow, Real.log_zpow, h2, h1, hN]
    convert hu w using 2
    ring
  refine ⟨⟨fun w => ?_, fun v => (hmem v).le⟩, fun w => ?_, fun v => (inv_mem hmem v).le⟩
  · rw [← hN, ← Real.log_le_iff_le_exp (hpos _ _)]
    exact (abs_le.1 (hlog w)).2
  · rw [← hN, ← Real.log_le_iff_le_exp (hpos _ _), map_inv, Real.log_inv]
    linarith [(abs_le.1 (hlog w)).1]
end GlobalTheory.IdeleCovolume
