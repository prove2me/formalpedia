-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GoodHerm.annihilator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:40:31.813742+00:00
-- url     : https://prove2.me/submissions/c9f613be-82c6-4f28-be11-ecce40e1968d

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_22.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralHermitianVolumeOne
import Theorems.hex_aa.hex_1a.Thm_GlobalTheory_CompanionTheory_GoodHerm_GoodAt_sig_mem
import Theorems.hex_43.hex_7b.Thm_GlobalTheory_CompanionTheory_GoodHerm_GoodAt_smul_mem
import Theorems.hex_aa.hex_92.Thm_GlobalTheory_CompanionTheory_GoodHerm_pair_testMat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_af.hex_c2.Thm_GlobalTheory_SmoothForms_Reduce_sig_mem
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GoodHerm
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.SiegelWeilFormula.Gunr PositivityTheory.PfSWUS.Loc Topology
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M n d : ℕ} {J : Matrix (Fin M) (Fin M) E} {T : Matrix (Fin n) (Fin n) E}
  {bs : Module.Basis (Fin d) F E} {v : HeightOneSpectrum (𝓞 F)} {ψv : Fv F v → ℂ} {S : Subring (Fv F v ⊗[F] E)}
  {σS : S →+* S} {ϖ : Fv F v} {ε : ℤ}
namespace GlobalTheory.CompanionTheory.GoodHerm
theorem _root_.solution (hG : GoodLoc σ J T bs v ψv S σS ϖ ε) (y : HermR (Fv F v) σ n) :
    (∀ x ∈ H0 S σ n, ψv (pairHerm (Fv F v) σ n x y) = 1) ↔ y ∈ H0 S σ n := by
  constructor
  · intro h a b

    refine (hG.trace_dual _).1 fun s hs => ?_
    rw [mul_comm]
    refine (hG.psi_cond _).1 fun c hc => ?_
    have hcs : c • s ∈ S := GoodAt.smul_mem hG hc hs
    have hx : (⟨testMat σ b a (c • s), testMat_mem hG b a hcs⟩ : HermR (Fv F v) σ n) ∈ H0 S σ n := by
      intro i j
      show testMat σ b a (c • s) i j ∈ S
      refine add_mem ?_ ?_
      · split_ifs
        · exact hcs
        · exact zero_mem _
      · split_ifs
        · exact GoodAt.sig_mem hG hcs
        · exact zero_mem _
    have := h _ hx
    rw [pair_testMat bs hG b a hcs y, smul_mul_assoc, map_smul, smul_eq_mul, mul_comm] at this
    exact this
  · intro hy x hx
    refine hG.psi_of_mem ?_
    unfold pairHerm
    have hh : algebraMap F (Fv F v) (1 / 2) ∈ v.adicCompletionIntegers F := by
      have : algebraMap F (Fv F v) (1 / 2) = (2 : Fv F v)⁻¹ := by
        rw [one_div, map_inv₀, map_ofNat]
      rw [this]
      exact hG.half_mem
    refine mul_mem hh (hG.trace_mem ?_)
    exact sum_mem fun i _ => sum_mem fun j _ => mul_mem (hx i j) (hy j i)
end GlobalTheory.CompanionTheory.GoodHerm
