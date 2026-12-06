-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.GReal.integral_whI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:45:47.663919+00:00
-- url     : https://prove2.me/submissions/97e4bc9e-13be-4c4d-a2ff-0912702d7cd6

import Definitions.hex_ba.hex_a4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_GramPreimageBox
import Definitions.hex_e5.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_ExistsSchwartzPolyGauss
import Definitions.hex_57.hex_f9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_ExistsBumpFourier
import Definitions.hex_46.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_EqOfBox
import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_ac.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_CpowProdOfReal
import Theorems.hex_70.hex_39.Thm_PositivityTheory_SiegelWeilFormula_GReal_nnreal_smul_eq
import Theorems.hex_e1.hex_dd.Thm_PositivityTheory_SiegelWeilFormula_GReal_whI_eq
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_6a.hex_09.Thm_PositivityTheory_SiegelWeilFormula_GReal_borel_herm
import Theorems.hex_5b.hex_4c.Thm_PositivityTheory_SiegelWeilFormula_GReal_borel_tens
import Theorems.hex_78.hex_43.Thm_PositivityTheory_SiegelWeilFormula_GReal_secondCountable_tens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GReal
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.Gen
open scoped TensorProduct Matrix NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.GReal
theorem _root_.solution (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (ψ : AddChar (AF F) ℂ) {ι : Type} [Fintype ι]
    (θ : ι → (Ainf F ⊗[F] E →+* ℂ)) (l : ι → ℝ) (hP : IsPlaces σ ψ θ l) {M n : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (ε : ι → Fin M → Bool) (fr : ι → GL (Fin M) ℂ) (hfr : IsFrames J θ ε fr) (g : ι → GL (Fin n) ℂ) (P : ι → PX M n)
    (μ : Measure (Fin n → Fin M → Ainf F ⊗[F] E)) (eC : (Fin n → Fin M → Ainf F ⊗[F] E) ≃ₜ+ (ι → Fin M → Fin n → ℂ))
    (heC : ⇑eC = crdAll θ fr g) (cμ : ℝ≥0) (hcμ : μ.map eC = cμ • volume) (ν : Measure (HermR (Ainf F) σ n))
    (eb : HermR (Ainf F) σ n ≃ₜ+ (ι → WR.E n)) (heb : ⇑eb = ybAll σ θ g) (cb : ℝ≥0) (hcb : ν.map eb = cb • volume)
    (T : HermR (Ainf F) σ n) (z : ℂ)
    (hint : ∀ i, Integrable (fw (ε i) (l i) (P i) (ygAll σ θ g T i) (z - ((M : ℂ) - n) / 2))) :
    Integrable (whI (Ainf F) σ J (psiInf F ψ) μ (phiInf θ l fr g P) (nuInf θ g) T.1 z) ν ∧
      ∫ b, whI (Ainf F) σ J (psiInf F ψ) μ (phiInf θ l fr g P) (nuInf θ g) T.1 z b ∂ν =
        (cb : ℂ) * (cμ : ℂ) * ∏ i, ∫ y, fw (ε i) (l i) (P i) (ygAll σ θ g T i) (z - ((M : ℂ) - n) / 2) y := by
  classical
  haveI : IsTotallyReal F := hCM.1
  haveI := secondCountable_tens (F := F) (E := E)
  haveI := borel_tens (F := F) (E := E)
  haveI := borel_herm (F := F) (E := E) σ n
  have hme : MeasurableEmbedding (eb : HermR (Ainf F) σ n → (ι → WR.E n)) := eb.toHomeomorph.measurableEmbedding
  set G : (ι → WR.E n) → ℂ := fun y => (cμ : ℂ) * ∏ i, fw (ε i) (l i) (P i) (ygAll σ θ g T i) (z - ((M : ℂ) - n) / 2) (y i)
    with hG
  have hfun : whI (Ainf F) σ J (psiInf F ψ) μ (phiInf θ l fr g P) (nuInf θ g) T.1 z = G ∘ eb := by
    funext b
    rw [whI_eq σ hCM ψ θ l hP J ε fr hfr g P μ eC heC cμ hcμ T b z, Function.comp_apply, hG, heb]
  have hGint : Integrable G (volume : Measure (ι → WR.E n)) :=
    (Integrable.fintype_prod (μ := fun _ => (volume : Measure (WR.E n))) hint).const_mul _
  rw [hfun]
  refine ⟨hme.integrable_map_iff.1 (by rw [hcb]; exact hGint.smul_measure_nnreal), ?_⟩
  rw [show (∫ b, (G ∘ eb) b ∂ν) = ∫ b, G (eb b) ∂ν from rfl, ← hme.integral_map G, hcb, integral_smul_nnreal_measure,
    nnreal_smul_eq, hG, integral_const_mul,
    integral_fintype_prod_volume_eq_prod (f := fun i y => fw (ε i) (l i) (P i) (ygAll σ θ g T i) (z - ((M : ℂ) - n) / 2) y)]
  ring
end PositivityTheory.SiegelWeilFormula.GReal
