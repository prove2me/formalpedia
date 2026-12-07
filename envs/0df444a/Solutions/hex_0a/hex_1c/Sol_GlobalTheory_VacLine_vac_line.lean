-- Prove2me | solution 1 for GlobalTheory.VacLine.vac_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:28:34.094939+00:00
-- url     : https://prove2.me/submissions/b6c13c89-2306-4b11-bd70-26d7ce9f97e7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_27.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalVacuumEigenLatticeStatement
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumEigenAtAllPlacesStatement
import Definitions.hex_ea.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzAdelicSliceSmoothStatement
import Definitions.hex_a8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepSliceFiniteOpStatement
import Definitions.hex_bd.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumUniqueProductEigenStatement
import Definitions.hex_32.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumProductExistsNonzeroStatement
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepScalarCharOfSignature
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_49.hex_31.Thm_GlobalTheory_SmallExtLift_Rel_slice
import Theorems.hex_f4.hex_95.Thm_GlobalTheory_T_local_vacuum_eigen_lattice
import Theorems.hex_b4.hex_4c.Thm_GlobalTheory_T_schwartz_adelic_slice_smooth
import Theorems.hex_28.hex_d5.Thm_GlobalTheory_T_vacuum_eigen_at_all_places
import Theorems.hex_5f.hex_9c.Thm_GlobalTheory_T_vacuum_product_exists_nonzero
import Theorems.hex_4c.hex_36.Thm_GlobalTheory_T_vacuum_unique_product_eigen
import Theorems.hex_56.hex_02.Thm_GlobalTheory_T_weil_rep_slice_finite_op
import Theorems.hex_6d.hex_fe.Thm_GlobalTheory_VacLine_at_latAtV
import Theorems.hex_82.hex_98.Thm_GlobalTheory_VacLine_mkPt_eq
import Theorems.hex_60.hex_55.Thm_GlobalTheory_VacLine_pure_mkPt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
open GlobalTheory GlobalTheory.VacLine
namespace GlobalTheory.VacLine
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (B : Base F E) {n d : ℕ} (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (r s r' s' : ℕ),
    B.IsGood σ → X.IsHerm σ B r s → W.IsSkew σ B r' s' → M.IsGood B.ψ →
    ∀ c : Pl F → Matrix (Fin n) (Fin d) (AE F E) → ℂ,
      (∀ v, ∀ γ ∈ latAtV X W v, ∀ f : SInf F (Fin n × Fin d), M.co.rho B.ψ γ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f M.vac) = c v γ • GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f M.vac) →
      ∀ Ψ ∈ schA F (Fin n × Fin d), (∀ v, ∀ γ ∈ latAtV X W v, M.co.rho B.ψ γ Ψ = c v γ • Ψ) →
        ∃ f₁ : SInf F (Fin n × Fin d), Ψ = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f₁ M.vac := by
  intro F E _ _ _ _ _ σ B n d X W M r s r' s' hB hX hW hM c hc Ψ hΨ hΨc
  have hstd : ∀ᶠ v in cofinite, M.vac v = indO v := by
    filter_upwards [hM.std] with u hu
    rw [hu]
    rfl
  have hveig := GlobalTheory.T.vacuum_eigen_at_all_places M B.ψ hM c hc
  let Q : ∀ v : Pl F, Set (((Fin n × Fin d → Fv F v) × (Fin n × Fin d → Fv F v)) × ℂ) :=
    fun v => {q | ∃ γ ∈ latAtV X W v, q = (locPt v (M.co.e γ), c v γ)}
  have hline : ∀ v, ∀ φ ∈ SB (Fin n × Fin d → Fv F v), (∀ q ∈ Q v, locOp B.ψ v q.1 φ = q.2 • φ) →
      ∃ a : ℂ, φ = a • M.vac v := by
    intro v φ hφ hq
    refine GlobalTheory.T.local_vacuum_eigen_lattice B X W M r s r' s' hB hX hW hM v (c v) (hveig v) φ hφ fun γ hγ => ?_
    exact hq (locPt v (M.co.e γ), c v γ) ⟨γ, hγ, rfl⟩
  obtain ⟨y₀, hy₀⟩ := GlobalTheory.T.vacuum_product_exists_nonzero M.vac (fun v => (hM.vac v).2.1) hstd
  obtain ⟨hF, hSB⟩ := GlobalTheory.T.schwartz_adelic_slice_smooth Ψ hΨ
  obtain ⟨f₀, hf₀⟩ := hF y₀
  have heig : ∀ x, ∀ v, ∀ q ∈ Q v, finOp B.ψ v q.1 (slice Ψ x) = q.2 • slice Ψ x := by
    intro x v q hq
    obtain ⟨γ, hγ, rfl⟩ := hq
    rw [← GlobalTheory.T.weil_rep_slice_finite_op M B.ψ v γ (at_latAtV hγ) Ψ x, hΨc v γ hγ]
    rfl
  have hfac : ∀ x, ∃ a : ℂ, slice Ψ x = a • vacProd M.vac := fun x =>
    GlobalTheory.T.vacuum_unique_product_eigen B.ψ M.vac Q (fun v => (hM.vac v).1) (fun v => (hM.vac v).2.1) hstd hline (slice Ψ x) (hSB x) (heig x)
  choose a ha using hfac
  refine ⟨(vacProd M.vac y₀)⁻¹ • f₀, ?_⟩
  funext z
  have hz := mkPt_eq z
  have h1 : Ψ (mkPt (fun i => evI F (z i)) (fun i => (z i).2)) =
      a (fun i => evI F (z i)) * vacProd M.vac (fun i => (z i).2) := congrFun (ha _) _
  have h2 : f₀ (fun i => evI F (z i)) = a (fun i => evI F (z i)) * vacProd M.vac y₀ := by
    rw [← hf₀]; exact congrFun (ha _) y₀
  rw [← hz, pure_mkPt, h1, SchwartzMap.smul_apply, h2, smul_eq_mul]
  field_simp
end GlobalTheory.VacLine
