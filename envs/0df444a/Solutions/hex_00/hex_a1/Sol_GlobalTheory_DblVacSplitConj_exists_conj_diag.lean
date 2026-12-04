-- Prove2me | solution 1 for GlobalTheory.DblVacSplitConj.exists_conj_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:37.148098+00:00
-- url     : https://prove2.me/submissions/ee56ae82-20d2-4dbd-b073-a9931f017b63

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMem
import Definitions.hex_9c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagMemDoubledVacuumLatticeStabilizer
import Definitions.hex_c7.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLatticeDoubleVector
import Theorems.hex_7f.hex_2c.Thm_GlobalTheory_DblVacSplitConj_swapM_mul_self
import Theorems.hex_ce.hex_71.Thm_GlobalTheory_DblVacSplitConj_swapM_unitary
import Theorems.hex_92.hex_e1.Thm_GlobalTheory_DblVacSplitConj_swapM_conj_cols
import Theorems.hex_59.hex_2d.Thm_P2M_GlobalTheory_DblVacSplitConj_idem_unit__824aed374bba
import Theorems.hex_77.hex_5e.Thm_GlobalTheory_DblVacSplitConj_swapM_mulVec
import Theorems.hex_c7.hex_59.Thm_GlobalTheory_DblVacSplitConj_smul_swapM_sub_one
import Theorems.hex_d4.hex_c0.Thm_GlobalTheory_DblVacSplitConj_swapM_map
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f3.hex_b3.Thm_GlobalTheory_DblVacDiag_mat_inv_mul_mat
import Theorems.hex_07.hex_fb.Thm_GlobalTheory_DblVacDiag_mat_mul_mat_inv
import Theorems.hex_11.hex_c7.Thm_GlobalTheory_DblVacFlip_inv_mem_KD
import Theorems.hex_b8.hex_5d.Thm_GlobalTheory_DblVacFlip_mul_mem_KD
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacSplitConj
open GlobalTheory.DblVac Matrix
local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B
namespace GlobalTheory.DblVacSplitConj
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    {d : ℕ} (V : Spc F E d) (v : Pl F) (e : AF F) (θ : AE F E),
    At (evFin F v) e → evFin F v e = 1 → e * e = e → θ * θ = θ → θ * cA σ θ = 0 →
    θ + cA σ θ = algebraMap (AF F) (AE F E) e →
    (∀ z ∈ GlobalTheory.InertSph.latAt V v, θ • z ∈ GlobalTheory.InertSph.latAt V v ∧ cA σ θ • z ∈ GlobalTheory.InertSph.latAt V v) →
    ∃ w₀ ∈ GlobalTheory.DblVac.KD σ V v, ∀ k ∈ GlobalTheory.InertSph.KAt σ V v, ∀ gd : GlobalTheory.DblVac.UD σ V,
      ((gd : GL (Fin d ⊕ Fin d) (AE F E)) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) (AE F E)) = Matrix.fromBlocks (mat k) 0 0 1 →
      gd ∈ GlobalTheory.DblVac.KD σ V v →
      w₀ * gd * w₀⁻¹ ∈ GlobalTheory.DblVac.KD σ V v ∧ w₀ * gd * w₀⁻¹ ∈ GlobalTheory.DblVac.PDiag σ V := by
  intro F E _ _ _ _ _ σ d V v e θ hat hev _ ha hab hsum hlat
  have hb : cA σ θ * cA σ θ = cA σ θ := by rw [← map_mul, ha]
  have hcb : cA σ (cA σ θ) = θ := by
    have h := congrArg (cA σ) hsum
    rw [map_add, AlgHom.commutes, ← hsum] at h
    linear_combination h
  have hw2 := swapM_mul_self (d := d) ha hb hab
  have hU : (swapM d θ (cA σ θ))ᵀ * dbl (incM F V.J) * (swapM d θ (cA σ θ)).map (cA σ) = dbl (incM F V.J) := by
    have h := swapM_map (d := d) (cA σ).toRingHom (a := θ) (b := cA σ θ) rfl hcb
    have h' : (swapM d θ (cA σ θ)).map (cA σ) = _ := h
    rw [h']
    exact swapM_unitary ha hb hab _
  let w : UD σ V := ⟨⟨swapM d θ (cA σ θ), swapM d θ (cA σ θ), hw2, hw2⟩, hU⟩
  have hlatD : ∀ z ∈ latD V v, swapM d θ (cA σ θ) *ᵥ z ∈ latD V v := by
    intro z hz
    obtain ⟨h1, h2⟩ := swapM_mulVec θ (cA σ θ) z
    have hs := add_mem (hlat _ hz.2).1 (hlat _ hz.2).2
    refine ⟨?_, ?_⟩
    · rw [h1]; exact sub_mem hz.1 (hlat _ hz.2).2
    · rw [h2]; exact add_mem (hlat _ hz.1).1 (sub_mem (sub_mem hz.2 hs) hs)
  have hw : w ∈ KD σ V v := by
    refine ⟨fun u hu => ?_, fun z hz => ⟨hlatD z hz, hlatD z hz⟩⟩
    have hue : algebraMap (AF F) (AE F E) u * (θ + cA σ θ) = 0 := by
      have h0 : u * e = 0 := hat u hu
      rw [hsum, ← map_mul, h0, map_zero]
    have h := smul_swapM_sub_one (d := d) (u := algebraMap (AF F) (AE F E) u) (a := θ) (b := cA σ θ)
      (by linear_combination θ * hue - algebraMap (AF F) (AE F E) u * (ha + hab))
      (by linear_combination cA σ θ * hue - algebraMap (AF F) (AE F E) u * (hb + hab))
    rw [algebraMap_smul] at h
    exact h
  refine ⟨w, hw, fun k hk gd hgd hgK => ⟨GlobalTheory.DblVacFlip.mul_mem_KD (GlobalTheory.DblVacFlip.mul_mem_KD hw hgK)
    (GlobalTheory.DblVacFlip.inv_mem_KD hw), ?_⟩⟩
  have hK : (1 - (θ + cA σ θ)) • (mat k - 1) = 0 := by
    have h0 : (1 - e) • (mat k - 1) = 0 := hk.1 (1 - e) (by rw [map_sub, map_one, hev, sub_self])
    rw [hsum, ← map_one (algebraMap (AF F) (AE F E)), ← map_sub, algebraMap_smul, h0]
  refine ⟨⟨1 + θ • (mat k - 1), 1 + θ • (mat k⁻¹ - 1),
    idem_unit' ha _ _ (GlobalTheory.DblVacDiag.mat_mul_mat_inv k), idem_unit' ha _ _ (GlobalTheory.DblVacDiag.mat_inv_mul_mat k)⟩, ?_⟩
  have hgd' : matD gd = fromBlocks (mat k) 0 0 1 := hgd
  show (swapM d θ (cA σ θ) * matD gd * swapM d θ (cA σ θ)) ⬝ₘ diagCols (Fin d) = diagCols (Fin d) ⬝ₘ
    (1 + θ • (mat k - 1))
  rw [hgd']
  exact swapM_conj_cols ha hb hab _ hK
end GlobalTheory.DblVacSplitConj
