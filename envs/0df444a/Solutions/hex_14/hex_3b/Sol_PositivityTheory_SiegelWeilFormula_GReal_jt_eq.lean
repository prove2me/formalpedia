-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.GReal.jt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:24:47.874486+00:00
-- url     : https://prove2.me/submissions/a9611c30-3e2c-477a-abcc-c4cb48fda86c

import Definitions.hex_ba.hex_a4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_GramPreimageBox
import Definitions.hex_e5.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_ExistsSchwartzPolyGauss
import Definitions.hex_57.hex_f9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_ExistsBumpFourier
import Definitions.hex_46.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_EqOfBox
import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_ac.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_CpowProdOfReal
import Theorems.hex_70.hex_39.Thm_PositivityTheory_SiegelWeilFormula_GReal_nnreal_smul_eq
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_6a.hex_09.Thm_PositivityTheory_SiegelWeilFormula_GReal_borel_herm
import Theorems.hex_5b.hex_4c.Thm_PositivityTheory_SiegelWeilFormula_GReal_borel_tens
import Theorems.hex_7a.hex_32.Thm_PositivityTheory_SiegelWeilFormula_GReal_phi_mul_psi
import Theorems.hex_78.hex_43.Thm_PositivityTheory_SiegelWeilFormula_GReal_secondCountable_tens
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
    (heC : ⇑eC = crdAll θ fr g) (cμ : ℝ≥0) (hcμ : μ.map eC = cμ • volume) (b : HermR (Ainf F) σ n) :
    jtR (Ainf F) σ J (psiInf F ψ) μ (phiInf θ l fr g P) b =
      (cμ : ℂ) * ∏ i, secN (ε i) (2 * Real.pi * |l i|) (2 * Real.pi * l i) (P i) (herm (ybAll σ θ g b i)) := by
  classical
  haveI : IsTotallyReal F := hCM.1
  haveI := secondCountable_tens (F := F) (E := E)
  haveI := borel_tens (F := F) (E := E)
  haveI := borel_herm (F := F) (E := E) σ n
  have hme : MeasurableEmbedding (eC : (Fin n → Fin M → Ainf F ⊗[F] E) → (ι → Fin M → Fin n → ℂ)) :=
    eC.toHomeomorph.measurableEmbedding
  unfold jtR
  simp_rw [phi_mul_psi σ hCM ψ θ l hP J ε fr hfr g P b, ← heC]
  rw [← hme.integral_map (fun x => ∏ i, (evX (P i) (x i) * gs (2 * Real.pi * |l i|) (x i) *
      Complex.exp (Complex.I * ((2 * Real.pi * l i : ℝ) : ℂ) * (herm (ybAll σ θ g b i) * gramX (ε i) (x i)).trace))),
    hcμ, integral_smul_nnreal_measure, nnreal_smul_eq]
  congr 1
  exact integral_fintype_prod_volume_eq_prod (f := fun i x => evX (P i) x * gs (2 * Real.pi * |l i|) x *
      Complex.exp (Complex.I * ((2 * Real.pi * l i : ℝ) : ℂ) * (herm (ybAll σ θ g b i) * gramX (ε i) x).trace))
end PositivityTheory.SiegelWeilFormula.GReal
