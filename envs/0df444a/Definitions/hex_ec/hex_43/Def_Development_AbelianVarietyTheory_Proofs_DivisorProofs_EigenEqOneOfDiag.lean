-- Prove2me | Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenEqOneOfDiag
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenEqOneOfDiag
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:08:24.549133+00:00
-- url     : https://prove2.me/theorems/ec43f7e2-c250-5eaa-8998-27dc86e95c12
-- title:
--   Eigen Eq One Of Diag
-- statement:
--   Definitions and structural lemmas for Eigen Eq One Of Diag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenEqOneOfDiag.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumHeisenbergEigenDoubledLattice
import Definitions.hex_5d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledStabilizerWeilOperatorTransportsLatticeEi
import Definitions.hex_03.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceDoubledEigenfunctionsLineVacuum
import Definitions.hex_eb.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumEigenInertPlaceLatticeStabiliser
import Definitions.hex_e8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumEigenvalueEqOneInertPlace
import Definitions.hex_90.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBoxTensorLeftFixedLinearApply
import Definitions.hex_8c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMemStatement
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_c6.hex_eb.Thm_GlobalTheory_BigCell_e1
import Theorems.hex_6d.hex_a8.Thm_GlobalTheory_BigCell_e2
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_9e.hex_6a.Thm_GlobalTheory_ConjSch_star_mem_schA
import Theorems.hex_75.hex_f0.Thm_GlobalTheory_DblGenV_KD_inv
import Theorems.hex_b7.hex_b8.Thm_GlobalTheory_DblGenV_KD_mul
import Theorems.hex_4a.hex_26.Thm_GlobalTheory_DblGenV_PDiag_inv
import Theorems.hex_69.hex_26.Thm_GlobalTheory_DblVacEigen_doubled_vac_eigen
import Theorems.hex_9c.hex_f2.Thm_GlobalTheory_DblVacFactor_KD_inv
import Theorems.hex_ff.hex_6e.Thm_GlobalTheory_DblVacFactor_KD_mul
import Theorems.hex_23.hex_e8.Thm_GlobalTheory_DblVacSiegelV_eigen_eq_one_of_diag
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_DblVacSiegel_chr_det_eq_one
import Theorems.hex_0f.hex_90.Thm_GlobalTheory_DblVacSiegel_eigen_eq_one_of_diag
import Theorems.hex_71.hex_65.Thm_GlobalTheory_DblVacSiegel_lDiag_box_ne_zero
import Theorems.hex_99.hex_ae.Thm_GlobalTheory_DblVacSiegel_norm_eq_one_of_eigen
import Theorems.hex_b3.hex_59.Thm_GlobalTheory_DblVacTransport_cols_mem
import Theorems.hex_18.hex_ab.Thm_GlobalTheory_DiagForm_lDiag_adm
import Theorems.hex_50.hex_56.Thm_GlobalTheory_DiagForm_lDiag_schr
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_FinWeilO_IsLatRep_unit
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_52.hex_af.Thm_GlobalTheory_SchAConj_star_mem_schA
import Theorems.hex_7d.hex_65.Thm_GlobalTheory_SchwartzBox_boxFun_mem_schA
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_49.hex_f1.Thm_P2M_GlobalTheory_VDblEig_boxFun_mem_SB__3f5494a45d97
import Theorems.hex_04.hex_02.Thm_P2M_GlobalTheory_VDblEig_star_mem_SB__41a13bbf2544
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc GlobalTheory.ThK
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.PairDblVac
open GlobalTheory.DblVacEigen hiding doubled_vac_eigen
open GlobalTheory.DblVacTransport (cols_mem)
open GlobalTheory.VDblEig (boxFun_mem_SB' star_mem_SB')
open GlobalTheory.DblVacSiegel hiding eigen_eq_one_of_diag
open GlobalTheory.DblGenV (KD_mul KD_inv PDiag_inv)
theorem eigen_eq_one_of_diag : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r₀ s₀ r₁ s₁ : ℕ),
    IsPair B M χX χW om r₀ s₀ r₁ s₁ →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w → UnrAt χW w →
    ∀ (d' : Darboux (symp (cA σ) (-1 : AE F E) (incM F W.J) (incM F X.J)) (Fin n × Fin d)),
    (∀ x : Matrix (Fin n) (Fin d) (AE F E), d'.e xᵀ = M.co.e x) →
    ∀ (dd : Darboux (symp (cA σ) (-1 : AE F E) (incM F W.J) (dbl (incM F X.J))) ((Fin n × Fin d) ⊕ (Fin n × Fin d)))
      (omd : GlobalTheory.DblVac.UD σ X →* Module.End ℂ (((Fin n × Fin d) ⊕ (Fin n × Fin d) → AF F) → ℂ)),
    IsDblCoord (cA σ) (-1 : AE F E) (incM F W.J) (incM F X.J) d' dd →
    IsUWeilSplit (cA σ) (adeleClass F) B.ψ (-1 : AE F E) (incM F W.J) (dbl (incM F X.J)) dd χW (diagCols (Fin n)) omd →
    ∀ r : (Fin n × Fin d → AF F) → ℂ, Rest (evFin F v) (M.vac v) r → tens (evFin F v) (M.vac v) r ≠ 0 →
    ∀ p ∈ GlobalTheory.DblVac.KD σ X v, p ∈ GlobalTheory.DblVac.PDiag σ X → ∀ μ : ℂ,
      omd p (boxFun (tens (evFin F v) (M.vac v) r) (fun x => star (tens (evFin F v) (M.vac v) r x))) =
        μ • boxFun (tens (evFin F v) (M.vac v) r) (fun x => star (tens (evFin F v) (M.vac v) r x)) → μ = 1 := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r₀ s₀ r₁ s₁ hT v w hw hv d' _ dd omd hdd hW r hr h0 p hp hpd μ hμ
  obtain ⟨t, ht₀⟩ := hpd
  have ht : GlobalTheory.DblVac.matD p * (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) =
      (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) * (t : Matrix (Fin n) (Fin n) (AE F E)) := ht₀
  have hF := hT.base.cm.1
  set Ψ := tens (evFin F v) (M.vac v) r with hΨ
  have hS := GlobalTheory.SchwartzBox.boxFun_mem_schA F _ _ Ψ hr.2 _ (GlobalTheory.SchAConj.star_mem_schA F _ Ψ hr.2)
  have hl := lDiag_box_ne_zero hF hr.2 h0
  have hS0 : (boxFun Ψ fun x => star (Ψ x)) ≠ 0 := fun h => hl (by rw [h, map_zero])
  have hn := norm_eq_one_of_eigen hF hW.2.1.unit hS hS0 hμ
  have hrule := hW.2.2 _ DiagForm.lDiag_adm (fun z φ hφ => by
    have e : z * (diagCols (Fin n) : Matrix _ _ (AE F E))ᵀ = Matrix.fromCols z z := by
      rw [diagCols, Matrix.transpose_fromRows, Matrix.mul_fromCols, Matrix.transpose_one, Matrix.mul_one]
    rw [e, Darboux.rho, hdd]
    exact DiagForm.lDiag_schr B.ψ _ _ hφ) p t ht _ hS
  have hvec : ∀ (g : GlobalTheory.DblVac.UD σ X) (s : Matrix (Fin n) (Fin n) (AE F E)),
      GlobalTheory.DblVac.matD g * (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) = (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) * s → ∀ z,
      (GlobalTheory.DblVac.matD g *ᵥ Sum.elim z z) ∘ Sum.inl = s *ᵥ z := fun g s hs z => by
    have e : ∀ z : Fin n → AE F E, (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) *ᵥ z = Sum.elim z z := fun z => by
      rw [diagCols, Matrix.fromRows_mulVec, Matrix.one_mulVec]
    rw [← e, Matrix.mulVec_mulVec, hs, ← Matrix.mulVec_mulVec, e]
    rfl
  have ht' : GlobalTheory.DblVac.matD p⁻¹ * (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) =
      (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) * ((t⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) := by
    have e1 : GlobalTheory.DblVac.matD p⁻¹ * GlobalTheory.DblVac.matD p = 1 := p.1.inv_mul
    calc _ = GlobalTheory.DblVac.matD p⁻¹ * ((diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) * (t : Matrix (Fin n) (Fin n) (AE F E))) *
          ((t⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, t.mul_inv, Matrix.mul_one]
      _ = _ := by rw [← ht, ← Matrix.mul_assoc, e1, Matrix.one_mul]
  have hunr : UnrAt χW w := hv
  have hβ : χW (Matrix.GeneralLinearGroup.det t) = 1 := by
    refine chr_det_eq_one X hT.herm.lat hw hunr t (fun u hu => ?_) fun z hz => ?_
    · have e1 : (GlobalTheory.DblVac.matD p - 1) * (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) =
          (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) * ((t : Matrix (Fin n) (Fin n) (AE F E)) - 1) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, ht, Matrix.one_mul, Matrix.mul_one]
      have e2 : (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) * (u • ((t : Matrix (Fin n) (Fin n) (AE F E)) - 1)) = 0 := by
        rw [Matrix.mul_smul, ← e1, ← Matrix.smul_mul, hp.1 u hu, Matrix.zero_mul]
      rw [diagCols, Matrix.fromRows_mul, Matrix.one_mul] at e2
      ext i j
      exact congrFun (congrFun e2 (Sum.inl i)) j
    · have hz' := hp.2 (Sum.elim z z) ⟨hz, hz⟩
      exact ⟨hvec p _ ht z ▸ hz'.1.1, hvec p⁻¹ _ ht' z ▸ hz'.2.1⟩
  rw [hμ, map_smul, smul_eq_mul, hβ, Circle.coe_one, one_mul] at hrule
  have hμ' := mul_right_cancel₀ hl hrule
  rw [hμ', Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _)] at hn
  rw [hμ', hn, Complex.ofReal_one]
end GlobalTheory.PairDblVac
end


