-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GunrJt.image_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:49:59.981479+00:00
-- url     : https://prove2.me/submissions/0d726fa8-1985-417f-800f-35fe2dbe305d

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_a3.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeriesEqDens
import Definitions.hex_3c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeUnramifiedStatement
import Definitions.hex_93.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelCharactersUnramifiedStatement
import Definitions.hex_66.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelJointReduction
import Theorems.hex_d2.hex_38.Thm_GlobalTheory_CompanionTheory_GunrJt_coe_pow_mul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrJt
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M n d : ℕ} {J : Matrix (Fin M) (Fin M) E} {T : Matrix (Fin n) (Fin n) E}
  {bs : Module.Basis (Fin d) F E} {v : HeightOneSpectrum (𝓞 F)} {ψv : Fv F v → ℂ} {S : Subring (Fv F v ⊗[F] E)}
  {σS : S →+* S} {ϖ : Fv F v} {ε : ℤ}
namespace GlobalTheory.CompanionTheory.GunrJt
theorem _root_.solution (hG : GoodLoc σ J T bs v ψv S σS ϖ ε) (k : ℕ) :
    emb S M n '' {x | redHom hG.pS k M n x = 0} = {Y | ∀ a i, (ϖ ^ k)⁻¹ • Y a i ∈ S} := by
  have hϖ : ϖ ^ k ≠ 0 := pow_ne_zero _ hG.unif_ne
  ext Y
  constructor
  · rintro ⟨x, hx, rfl⟩ a i
    have h0 : Ideal.Quotient.mk (lev hG.pS k) (x i a) = 0 := congrFun (congrFun hx i) a
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    show (ϖ ^ k)⁻¹ • (x i a : Fv F v ⊗[F] E) ∈ S
    rw [← hc, coe_pow_mul, smul_smul, inv_mul_cancel₀ hϖ, one_smul]
    exact c.2
  · intro hY
    refine ⟨Matrix.of fun i a => ⟨_, hY a i⟩ * hG.pS ^ k, ?_, ?_⟩
    · ext i a
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩)
    · funext a i
      show (((⟨_, hY a i⟩ : S) * hG.pS ^ k : S) : Fv F v ⊗[F] E) = Y a i
      rw [coe_pow_mul]
      show (ϖ ^ k) • ((ϖ ^ k)⁻¹ • Y a i) = Y a i
      rw [smul_smul, mul_inv_cancel₀ hϖ, one_smul]
end GlobalTheory.CompanionTheory.GunrJt
