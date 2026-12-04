-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BasisBase.core_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:37:28.818153+00:00
-- url     : https://prove2.me/submissions/87f496bb-10f5-40ec-9e83-c81ea1d74556

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijectiveStatement
import Definitions.hex_d6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltrationStatement
import Definitions.hex_75.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverFieldStatement
import Definitions.hex_b9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZKApply
import Definitions.hex_06.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPullBasisFiltrationStatement
import Definitions.hex_71.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientFiltrationBijectiveOfCoverStatement
import Definitions.hex_54.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasisBOfBcOn
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasisBase
universe w w'
namespace GlobalTheory.CompanionTheory.BasisBase
theorem _root_.solution {K B : Type} [Field K] [CommRing B] [Algebra K B] {I : Ideal B} {γ : DividedPowers I} {m : ℕ}
    (S : GrSplit K γ m) {V : Type w'} [AddCommGroup V] [Module K V] {W : Type w'} {Y : Type w'} [AddCommGroup W] [Module B W]
    [AddCommGroup Y] {M : Fin m → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (e : ∀ i, V →ₗ[K] M i) (μ : V → W) (qo : W →+ Y) {f : ∀ i, S.N i → M i → Y}
    (G : (∀ i, S.N i ⊗[K] M i) ≃+ Y) (hG : ∀ i n x, G (Pi.single i (n ⊗ₜ x)) = f i n x)
    (hf : ∀ i n x, f i n (e i x) = qo (S.ν i n • μ x)) {a : ℕ} (b : Fin a → V) (n : ∀ i, Fin a → S.N i) :
    qo (∑ t, (∑ i, S.ν i (n i t)) • μ (b t)) = G fun i => ∑ t, n i t ⊗ₜ[K] e i (b t) := by
  have h1 : (fun i => ∑ t, n i t ⊗ₜ[K] e i (b t)) =
      ∑ t, ∑ i, (Pi.single i (n i t ⊗ₜ[K] e i (b t)) : ∀ i, S.N i ⊗[K] M i) := by
    funext i
    simp only [Finset.sum_apply, Pi.single_apply]
    simp
  rw [h1, map_sum]
  simp only [map_sum, hG, hf, Finset.sum_smul]
end GlobalTheory.CompanionTheory.BasisBase
