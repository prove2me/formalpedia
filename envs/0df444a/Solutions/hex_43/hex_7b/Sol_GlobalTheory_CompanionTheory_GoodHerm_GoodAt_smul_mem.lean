-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GoodHerm.GoodAt.smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T19:04:57.698946+00:00
-- url     : https://prove2.me/submissions/3adef384-d236-4ddf-b4e7-4595db3e001a

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_22.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralHermitianVolumeOne
import Theorems.hex_ef.hex_2e.Thm_GlobalTheory_CompanionTheory_GoodHerm_smul_mem_Rv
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GoodHerm
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.SiegelWeilFormula.Gunr PositivityTheory.PfSWUS.Loc Topology
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M n d : ℕ} {J : Matrix (Fin M) (Fin M) E} {T : Matrix (Fin n) (Fin n) E}
  {bs : Module.Basis (Fin d) F E} {v : HeightOneSpectrum (𝓞 F)} {ψv : Fv F v → ℂ} {S : Subring (Fv F v ⊗[F] E)}
  {σS : S →+* S} {ϖ : Fv F v} {ε : ℤ}
open GlobalTheory.CompanionTheory.GoodHerm.GoodAt
variable (hG : GoodLoc σ J T bs v ψv S σS ϖ ε)
include hG
namespace GlobalTheory.CompanionTheory.GoodHerm.GoodAt
theorem _root_.solution {c : Fv F v} (hc : c ∈ v.adicCompletionIntegers F) {s : Fv F v ⊗[F] E} (hs : s ∈ S) : c • s ∈ S := by
  have h : ∀ x, x ∈ S ↔ x ∈ Rv bs v := fun x => by rw [← hG.carrier]; rfl
  exact (h _).2 (smul_mem_Rv hc ((h _).1 hs))
end GlobalTheory.CompanionTheory.GoodHerm.GoodAt
