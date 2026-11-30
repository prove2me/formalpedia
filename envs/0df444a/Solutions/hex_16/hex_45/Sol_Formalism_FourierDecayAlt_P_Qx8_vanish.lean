-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:36:01.5558+00:00
-- url     : https://prove2.me/submissions/989cf1a7-98bf-4110-8170-8de06845f059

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
import Theorems.hex_37.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mul_uh
import Theorems.hex_e9.hex_89.Thm_Formalism_FourierDecayAlt_P_Qx8_mul_inv_uh
import Theorems.hex_67.hex_bb.Thm_Formalism_FourierDecayAlt_P_Qx8_nlev_inv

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
open Topology Formalism.YangianSpanCharacter.T
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.Qx8
theorem _root_.solution (hCD : CellDecomp) (hCl : CellDense) (l : Fin r) {D : Set (Mx k r)}
    (hD : IsDom k r z z' l.castSucc D) {F : Mx k r → (Wq →L[ℂ] Wp)} (hF : F ∈ FFl k r z z' π π' l.castSucc D)
    (h0 : ∀ c₀ : ℂ, c₀ ≠ 0 → ∀ g₁ ∈ Glev k r l.succ, w1 k r l c₀ * g₁ ∈ D → F (w1 k r l c₀ * g₁) = 0) :
    ∀ g ∈ Glev k r l.castSucc ∩ D, F g = 0 := by
  have hcell : ∀ g ∈ Glev k r l.castSucc ∩ D, g ∈ cellD k r l → F g = 0 := by
    intro g hg hc
    obtain ⟨n, hn, n', hn', g₁, hg₁, e⟩ := hCD k r l g ⟨hg.1, hc⟩
    set x := w1 k r l (herm (Hpk k r) (g *ᵥ bvec (eI k r l)) (bvec (eI k r l))) * g₁ with hx
    have hxe : x = (1 * n⁻¹) * g * (1 * n'⁻¹) := by
      rw [e, one_mul, one_mul]
      calc x = (n⁻¹ * n) * x * (n' * n'⁻¹) := by rw [inv_mul_uh hn.1.1, mul_inv_uh hn'.1.1, one_mul, mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hxm : x ∈ Glev k r l.castSucc ∩ D := by
      rw [hxe]
      exact dom_mem hD hg (uw_one z) (nlev_inv hn) (uw_one z') (nlev_inv hn')
    have hx0 : F x = 0 := h0 _ hc g₁ hg₁ hxm.2
    have hxn : x * n' ∈ Glev k r l.castSucc ∩ D := by
      have := dom_mem hD hxm (uw_one z) (nlev_one _) (uw_one z') hn'
      simpa only [one_mul] using this
    rw [e, Matrix.mul_assoc, hF.2.1 _ hxn n hn, hF.2.2.1 _ hxm n' hn', hx0, smul_zero, smul_zero]
  intro g hg
  obtain ⟨U, F', hU, hgU, hF', hFF'⟩ := hF.1 g hg
  by_contra hne
  rw [hFF' g hgU hg.1] at hne
  have hcont : ContinuousAt F' g := (hF'.continuousOn).continuousAt (hU.mem_nhds hgU)
  have hN : {y | F' y ≠ 0} ∈ 𝓝 g := hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hne)
  have hN2 : {y | F' y ≠ 0} ∩ (U ∩ D) ∈ 𝓝 g := Filter.inter_mem hN ((hU.inter hD.1).mem_nhds ⟨hgU, hg.2⟩)
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 (hCl k r l hg.1) _ hN2
  apply hy1.1
  rw [← hFF' y hy1.2.1 hy2.1]
  exact hcell y ⟨hy2.1, hy1.2.2⟩ hy2.2
end Formalism.FourierDecayAlt.P.Qx8
