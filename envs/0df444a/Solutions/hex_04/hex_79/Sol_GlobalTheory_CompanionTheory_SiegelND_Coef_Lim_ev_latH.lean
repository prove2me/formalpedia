-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.Coef.Lim.ev_latH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:52:25.826723+00:00
-- url     : https://prove2.me/submissions/6c70021b-4382-4976-9925-5dc769706a1e

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_eb.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasurableSetIntF
import Definitions.hex_f7.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinUnfoldingIdentity
import Theorems.hex_39.hex_e7.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_Lim_mem_latH_iff
import Theorems.hex_b2.hex_68.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_Lim_ev_rat
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_Lim_ev_cf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.Lim
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SiegelND.Coef.Lim
theorem _root_.solution (σ : E →ₐ[F] E) {d : ℕ} (b : Module.Basis (Fin d) F E) {n : ℕ} (y : HermR (AF F) σ n) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, hermV σ v (hermFin σ y) ∈ latH σ b v n := by
  have h1 : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ∀ (i j : Fin n) (k : Fin d),
      cf v b ((y : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) i j) k ∈ v.adicCompletionIntegers F :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun k => ev_cf b _ k
  have h2 : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ∀ k : Fin d,
      algebraMap F (Fv F v) (Algebra.trace F E (b k)) ∈ v.adicCompletionIntegers F :=
    Filter.eventually_all.2 fun k => ev_rat _
  filter_upwards [h1, h2, ev_rat (1 / 2 : F)] with v h1 h2 h3
  rw [mem_latH_iff]
  refine ⟨fun i => mul_mem h3 (sum_mem fun k _ => mul_mem (h1 i i k) (h2 k)), fun i j _ k => h1 i j k⟩
end GlobalTheory.CompanionTheory.SiegelND.Coef.Lim
