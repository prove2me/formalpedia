-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.kr_rightEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:01:02.778271+00:00
-- url     : https://prove2.me/submissions/b56bd95c-1b03-4a45-8601-5bed235e1576

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_cf.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RightSingleRule_PatEntryZero
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Theorems.hex_c6.hex_8c.Thm_Formalism_FourierDecayAlt_P_PBG_psi_mul_nset
import Theorems.hex_1c.hex_dd.Thm_Formalism_FourierDecayAlt_P_PBG_star_psi_mul
import Theorems.hex_a0.hex_79.Thm_Formalism_FourierDecayAlt_P_PBG_sigmaFinite_of_haar
import Theorems.hex_8b.hex_78.Thm_Formalism_FourierDecayAlt_P_PBG_isUnit_det_of_UH
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (Bs : B.RealPlaceData k r Wp Wq) (F : B.Mat k r → (Wq →L[ℂ] Wp)) (x n : B.Mat k r)
    (hn : n ∈ QuantumDeterminants.Nset k r) : Kr Bs F (x * n) = psi k r Bs.z' cStd n • Kr Bs F x := by
  have hU : IsUnit n.det := isUnit_det_of_UH hn.1
  haveI := sigmaFinite_of_haar Bs.haarN
  haveI := sigmaFinite_of_haar Bs.haarW'
  set e := (lmulHomeo n hU).toMeasurableEquiv with he
  set Φ : Mt k r × Mt k r ≃ᵐ Mt k r × Mt k r := MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) e with hΦ
  have hmpN : MeasurePreserving e Bs.μN Bs.μN := by
    refine ⟨e.measurable, ?_⟩
    have := Bs.haarN.left n hn
    have ee : ⇑e = lmulM n := by funext x; rfl
    rw [ee]; exact this
  have hmp : MeasurePreserving Φ (Bs.μW'.prod Bs.μN) (Bs.μW'.prod Bs.μN) :=
    (MeasurePreserving.id Bs.μW').prod hmpN

  have h1 : Kr Bs F x = ∫ p : Mt k r × Mt k r, star (psi k r Bs.z' cStd (Matrix.of (Φ p).2)) •
      (F (x * Matrix.of (Φ p).2 * Matrix.of (Φ p).1)).comp (Bs.π' (Matrix.of (Φ p).1)⁻¹) ∂(Bs.μW'.prod Bs.μN) := by
    unfold Kr
    exact (hmp.integral_comp' (fun p : Mt k r × Mt k r => star (psi k r Bs.z' cStd (Matrix.of p.2)) •
      (F (x * Matrix.of p.2 * Matrix.of p.1)).comp (Bs.π' (Matrix.of p.1)⁻¹))).symm

  have hae : ∀ᵐ p ∂(Bs.μW'.prod Bs.μN), p.2 ∈ QuantumDeterminants.Nset k r := by
    have h0 : Bs.μN (QuantumDeterminants.Nset k r)ᶜ = 0 := Bs.haarN.conc
    have : (Bs.μW'.prod Bs.μN) ((Set.univ : Set (Mt k r)) ×ˢ ((QuantumDeterminants.Nset k r)ᶜ : Set (Mt k r))) = 0 := by
      rw [Measure.prod_prod, h0, mul_zero]
    rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) this
    exact ⟨Set.mem_univ _, hp⟩
  have h2 : Kr Bs F x = star (psi k r Bs.z' cStd n) • Kr Bs F (x * n) := by
    rw [h1]
    unfold Kr
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    have hm : psi k r Bs.z' cStd (Matrix.of (Φ p).2) = psi k r Bs.z' cStd n * psi k r Bs.z' cStd (Matrix.of p.2) :=
      psi_mul_nset Bs.z' Bs.z'_mem cStd hn hp
    have hx : x * Matrix.of (Φ p).2 * Matrix.of (Φ p).1 = x * n * Matrix.of p.2 * Matrix.of p.1 := by
      show x * (n * Matrix.of p.2) * Matrix.of p.1 = _
      rw [Matrix.mul_assoc x n]
    have h1' : Matrix.of (Φ p).1 = Matrix.of p.1 := rfl
    rw [hm, hx, h1', star_mul, smul_smul, mul_comm (star (psi k r Bs.z' cStd (Matrix.of p.2)))]
  rw [h2, smul_smul, mul_comm (psi k r Bs.z' cStd n), star_psi_mul, one_smul]
end Formalism.FourierDecayAlt.P.PBG
