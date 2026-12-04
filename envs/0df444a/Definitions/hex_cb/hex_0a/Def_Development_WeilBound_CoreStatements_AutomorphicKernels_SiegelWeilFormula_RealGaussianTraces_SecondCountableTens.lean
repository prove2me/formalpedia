-- Prove2me | Definitions.hex_cb.hex_0a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_SecondCountableTens
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_SecondCountableTens
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:56:26.720482+00:00
-- url     : https://prove2.me/theorems/cb0a126b-97c8-5edc-a6bd-b6f6aff820e5
-- title:
--   Second Countable Tens
-- statement:
--   Definitions and structural lemmas for Second Countable Tens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealGaussianTraces/SecondCountableTens.lean

import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_47.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_Integr
import Definitions.hex_c2.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelWeilUnitaryConvergentOfSiegelWeilConvergen
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.GReal
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.Gen
open scoped TensorProduct Matrix NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def hinv {n : ℕ} (h : Matrix (Fin n) (Fin n) ℂ) : WR.E n := fun i j => (h i j).re + (h i j).im
def ybAll {n : ℕ} (σ : E →ₐ[F] E) {ι : Type} (θ : ι → (Ainf F ⊗[F] E →+* ℂ)) (g : ι → GL (Fin n) ℂ)
    (S : HermR (Ainf F) σ n) : ι → WR.E n :=
  fun i => hinv (((g i)⁻¹).1 * (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).map (θ i) * (((g i)⁻¹).1)ᴴ)
def ygAll {n : ℕ} (σ : E →ₐ[F] E) {ι : Type} (θ : ι → (Ainf F ⊗[F] E →+* ℂ)) (g : ι → GL (Fin n) ℂ)
    (S : HermR (Ainf F) σ n) : ι → WR.E n :=
  fun i => hinv (((g i).1)ᴴ * (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).map (θ i) * (g i).1)
def crdAll {M n : ℕ} {ι : Type} (θ : ι → (Ainf F ⊗[F] E →+* ℂ)) (fr : ι → GL (Fin M) ℂ) (g : ι → GL (Fin n) ℂ)
    (X : Fin n → Fin M → Ainf F ⊗[F] E) : ι → Fin M → Fin n → ℂ :=
  fun i => crd (θ i) (fr i) (g i) X
end PositivityTheory.SiegelWeilFormula.GReal


