-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelFrame.uH_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:03.070478+00:00
-- url     : https://prove2.me/submissions/611244e6-c672-4b3f-b15c-89be5152929d

import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesConvergent
import Definitions.hex_d7.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousDerivFamily
import Definitions.hex_8e.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteKTypeDecompositionStatement
import Definitions.hex_ea.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactFrameEquivStatement
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicIffFrameParabolicStatement
import Definitions.hex_59.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockDetParabolicFrameStatement
import Definitions.hex_9b.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinMultiplicativity
import Theorems.hex_3b.hex_a3.Thm_GlobalTheory_CompanionTheory_SiegelFrame_ext_mul
import Theorems.hex_b7.hex_ad.Thm_GlobalTheory_AutFunCounterexample_ext_mul
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_40.hex_e4.Thm_GlobalTheory_T_block_det_parabolic_frame
import Theorems.hex_9a.hex_8b.Thm_GlobalTheory_T_parabolic_iff_frame_parabolic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelFrame
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
namespace GlobalTheory.CompanionTheory.SiegelFrame
theorem _root_.solution (hD : Dict) (hBd : BdetLaw) (χ : Chr F E) (hg : (adCM σ χ).Good) (ε : ℤˣ) (b : GL (Fin n ⊕ Fin n) E)
    (hb : b.1ᵀ * dbl Y.J * b.1.map σ = Matrix.fromBlocks 0 1 (((ε : ℤ) : E) • 1) 0) (t₀ : GL (Fin n) E)
    (ht₀ : b.1.toCols₁ = diagCols (Fin n) * t₀.1) (K : Subgroup (G2 σ Y)) (hK : ∀ x, x ∈ K ↔ frameEquiv χ ε b hb x ∈ (adCM σ χ).uK ε (Fin n))
    (a : G2 σ Y → ℝ) (ha : IsHgt K a) (x : G2 σ Y) :
    0 < a x ∧ (adCM σ χ).uH ε (Set.univ : Set (Fin n)) (frameEquiv χ ε b hb x) = Real.log (a x) := by
  obtain ⟨p, t, hp, k, hk, rfl⟩ := ha.iwa x
  rw [ha.val p t hp k hk]
  have hpos : (0 : ℝ) < (GlobalTheory.Doubling.absE F E (Matrix.GeneralLinearGroup.det t) : ℝ) := by
    have : GlobalTheory.Doubling.absE F E (Matrix.GeneralLinearGroup.det t) ≠ 0 := by
      intro h0
      have h1 := map_mul (GlobalTheory.Doubling.absE F E) (Matrix.GeneralLinearGroup.det t) (Matrix.GeneralLinearGroup.det t)⁻¹
      rw [mul_inv_cancel, map_one, h0, zero_mul] at h1
      exact one_ne_zero h1
    exact_mod_cast pos_iff_ne_zero.2 this
  refine ⟨hpos, ?_⟩
  obtain ⟨-, hmul, -, -, hzero, -⟩ := hBd E (AE F E) (adCM σ χ) hg.toGoodL (Fin n ⊕ Fin n) (Sum.inl '' (Set.univ : Set (Fin n)))
  have hQ : frameEquiv χ ε b hb p ∈ (adCM σ χ).uQ ε (Set.univ : Set (Fin n)) :=
    (GlobalTheory.T.parabolic_iff_frame_parabolic F E σ n Y χ ε b hb t₀ ht₀ p).1 ⟨t, hp⟩
  rw [map_mul]
  have h1 : (adCM σ χ).uH ε (Set.univ : Set (Fin n)) (frameEquiv χ ε b hb p * frameEquiv χ ε b hb k) =
      (adCM σ χ).lg (bdet (Sum.inl '' (Set.univ : Set (Fin n))) (frameEquiv χ ε b hb p).1) := by
    refine ext_mul _ _ (fun q : (adCM σ χ).U ε (Fin n) => (adCM σ χ).lg (bdet (Sum.inl '' (Set.univ : Set (Fin n))) q.1)) ?_ ?_ hQ ((hK k).1 hk)
    · intro q₁ h₁ q₂ h₂
      show (adCM σ χ).lg (bdet _ (q₁.1 * q₂.1)) = _
      rw [hmul q₁.1 h₁ q₂.1 h₂, hg.lgmul]
    · intro r h₁ h₂
      exact hzero _ h₁ h₂
  rw [h1, GlobalTheory.T.block_det_parabolic_frame F E σ n Y χ ε b hb t₀ ht₀ p t hp]
  have h2 := (hD F E).2.2.2.2 (Matrix.GeneralLinearGroup.det t)
  show Real.log ((GroundTheory.Global.IdeleGroup.ideleModule E _ : ℝ)) = _
  rw [h2]
end GlobalTheory.CompanionTheory.SiegelFrame
