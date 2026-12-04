-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rds_adj_of_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:58:27.141191+00:00
-- url     : https://prove2.me/submissions/e6836c0d-5d71-4a67-8a59-8123e07de839

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hFd : RDSFund) (hS : RDSSection) (hP : RDSPair) (hRes : RDResRad) (hFF : RDOpFF) :
    ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ)
    (D : B.RealPlaceData P.k P.r Wp Wq), IsData P z z' π π' X μ L st l0 → 1 ≤ l0 → l0 ≤ P.k → D.z = z → D.z' = z' →
    D.π = π → D.π' = π' → 0 < P.r →
    ∀ (Θ : B.DiffOp P.k P.r Wp Wq) (a : Pr (RadSp P.k P.r z z' π π')), OpProp1 D Θ → RAdj μ a → RadApply1 a Θ →
      RadAdj1 a Θ := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr Θ a hO ha hA
  subst hz hz' hπ hπ'
  intro J hJ Φ hΦ x hx
  have hJ' : B.opAdj Θ J ∈ Q.FFl P.k P.r D.z D.z' D.π D.π' 0 (JF.Om P.k P.r D.z D.z') :=
    (hFF P.k P.r Wp Wq D Θ hO.1 hO.2.1 J hJ).2
  obtain ⟨Φ', hΦ'⟩ := hRes Wp Wq P D.z D.z' D.π D.π' X μ L st l0 hD (B.opAdj Θ J) hJ'
  have heq := hFd Wp Wq P D.z D.z' D.π D.π' X μ L st l0 D hD hl1 hl2 rfl rfl rfl rfl hr Φ' (a.2.unop Φ)
    (fun Ψ hΨ => by
      obtain ⟨K, hK, hKΨ⟩ := hS Wp Wq P D.z D.z' D.π D.π' X μ L st l0 D hD hl1 hl2 rfl rfl rfl rfl hr Ψ hΨ
      have h4 : ∀ y ∈ DomR P.k P.r D.z D.z',
          ((a.1 Ψ : RadSp P.k P.r D.z D.z' D.π D.π') : Fn P.k P.r (Wq →L[ℂ] Wp)) y.1 y.2 =
            resG P.k P.r (Fin.last P.r) (B.opApply Θ K) y.1 y.2 := fun y hy => (hA K hK Ψ hKΨ y hy).symm
      rw [hP Wp Wq P D.z D.z' D.π D.π' X μ L st l0 D hD hl1 hl2 rfl rfl rfl rfl hr Θ hO J K hJ hK Φ' Ψ Φ (a.1 Ψ)
        hΦ' hKΨ hΦ h4 hΨ, ha.2.2.2 Φ Ψ hΨ])
  rw [← hΦ' x hx]
  exact heq x hx
end Formalism.FourierDecayAlt.P.CutSE
