-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.geom_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:14:54.560046+00:00
-- url     : https://prove2.me/submissions/c5868082-8cf9-4bbd-a67f-a4cb70d0d9a3

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_48.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GammaFamilyCommuteGenerators
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_67.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulIntegralStatement
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Theorems.hex_c2.hex_d7.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_UH
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P_Qx8_fvec_last
import Theorems.hex_d5.hex_10.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_mulVec
import Theorems.hex_5b.hex_91.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_right__34189a3fdce0
import Theorems.hex_26.hex_ca.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_add_right__6879cf36a61e
import Theorems.hex_a2.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_conj
import Theorems.hex_a5.hex_b4.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mulVec_uh
import Theorems.hex_06.hex_2d.Thm_Formalism_FourierDecayAlt_P_Qx8_frame2_exists
import Theorems.hex_ec.hex_99.Thm_Formalism_FourierDecayAlt_P_Qx8_orth_unit
import Theorems.hex_69.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_self__1fb92c1e2c1d
import Theorems.hex_ed.hex_24.Thm_Formalism_FourierDecayAlt_P_Qx8_GGl_pos
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx8
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx8
theorem _root_.solution (hk : 1 ≤ k) {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z')
    (hT : 0 < Tz k r z) (hT' : 0 < Tz k r z') {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r))
    (hne : GGl k r z z' g ≠ 0) :
    ∃ (e' e'' : Fin (2 * r + k + 1) → ℂ) (Bs : Fin (k - 1) → Fin (2 * r + k + 1) → ℂ),
      (inWb k r e' ∧ herm (Hpk k r) e' z' = 0 ∧ herm (Hpk k r) e' e' = 1) ∧
      (inWb k r e'' ∧ herm (Hpk k r) e'' z = 0 ∧ herm (Hpk k r) e'' e'' = 1) ∧
      IsFrameOf k r [z', e'] Bs ∧ IsFrameOf k r [g⁻¹ *ᵥ z, z'] Bs ∧
      IsFrameOf k r [z, e''] (fun a => g *ᵥ Bs a) := by
  have hpos := GGl_pos hz hz' hT hT' hg hne
  set y := g⁻¹ *ᵥ z with hy
  have hgy : g *ᵥ y = z := inv_mulVec_uh hg.1 z
  have hginv : g⁻¹ ∈ Glev k r (Fin.last r) := by
    refine ⟨WeylGroupFacts.uh_inv hg.1, fun a ha => ⟨?_, ?_⟩⟩
    · conv_lhs => rw [← (hg.2 a ha).1]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (WeylGroupFacts.isUnit_of_uh hg.1), Matrix.one_mulVec]
    · conv_lhs => rw [← (hg.2 a ha).2]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (WeylGroupFacts.isUnit_of_uh hg.1), Matrix.one_mulVec]
  have hyW : inWb k r y := inWb_mulVec hginv hz
  have hyy : herm (Hpk k r) y y = -((Tz k r z : ℝ) : ℂ) := by
    rw [← herm_self', ← hgy, herm_UH hg.1]
  have hζ : herm (Hpk k r) z' y = zetaL k r z z' (Fin.last r) g := by
    unfold zetaL
    rw [fvec_last, fvec_last, ← hgy, herm_UH hg.1]
  have hG1 : 0 < Complex.normSq (herm (Hpk k r) z' y) - Tz k r z' * Tz k r z := by
    rw [hζ, mul_comm]; exact hpos
  have hG2 : 0 < Complex.normSq (herm (Hpk k r) y z') - Tz k r z * Tz k r z' := by
    rw [← herm_conj, hζ]
    have : Complex.normSq (star (zetaL k r z z' (Fin.last r) g)) = Complex.normSq (zetaL k r z z' (Fin.last r) g) :=
      Complex.normSq_conj _
    rw [this]; exact hpos
  obtain ⟨e', s, c, hs, he', he'W, he'z, he'e⟩ := orth_unit hyW hz' hT' hyy (herm_self' z') hG2
  obtain ⟨f, s₂, c₂, hs₂, hf, hfW, hfy, hff⟩ := orth_unit hz' hyW hT (herm_self' z') hyy hG1
  obtain ⟨Bs, hBs⟩ := frame2_exists hk hz' hT' he'W he'z he'e
  have hBz : ∀ a, herm (Hpk k r) (Bs a) z' = 0 := fun a => hBs.2.2 a z' (by simp)
  have hBe : ∀ a, herm (Hpk k r) (Bs a) e' = 0 := fun a => hBs.2.2 a e' (by simp)
  have hBy : ∀ a, herm (Hpk k r) (Bs a) y = 0 := by
    intro a
    have h := hBe a
    rw [he', herm_smul_right', herm_add_right', herm_smul_right', hBz, mul_zero, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (star_ne_zero.2 hs)
  have hBf : ∀ a, herm (Hpk k r) (Bs a) f = 0 := by
    intro a
    rw [hf, herm_smul_right', herm_add_right', herm_smul_right', hBz, hBy]; simp
  refine ⟨e', g *ᵥ f, Bs, ⟨he'W, he'z, he'e⟩, ⟨inWb_mulVec hg hfW, ?_, ?_⟩, hBs, ⟨hBs.1, hBs.2.1, ?_⟩,
    ⟨fun a => inWb_mulVec hg (hBs.1 a), ?_, ?_⟩⟩
  · rw [← hgy, herm_UH hg.1, hfy]
  · rw [herm_UH hg.1, hff]
  · intro a v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hBy a
    · exact hBz a
  · intro a b
    rw [herm_UH hg.1]; exact hBs.2.1 a b
  · intro a v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · conv_lhs => rw [← hgy]
      rw [herm_UH hg.1]; exact hBy a
    · rw [herm_UH hg.1]; exact hBf a
end Formalism.FourierDecayAlt.P.Qx8
