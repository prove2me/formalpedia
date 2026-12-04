-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.Jmu.exists_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:58:24.847092+00:00
-- url     : https://prove2.me/submissions/d9aea8b5-9a61-4709-8ef2-45135ab4e0b8

import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_88.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmu
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
attribute [instance] JDat.h1 JDat.h2 JDat.h3
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu
theorem _root_.solution (hDD : DDFormOne) (hI : Inputs) [CompleteSpace Wp] [FiniteDimensional ℂ Wp] [CompleteSpace Wq]
    [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) (ε : Fin (2 * r + k + 1) → Bool)
    (lam : Fin (2 * r + k + 1) → ℝ) (h : ℝ) (u u' : Fin k → ℝ) (νq νq' : Measure (Formalism.QuantumDeterminants.Mt k r))
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mx k r → (H →L[ℂ] H)) (w0 : H)
    (hs : Side k r ε lam h σ w0 Bs.z Formalism.QuantumDeterminants.cStd u Bs.π Bs.μW Bs.μN Bs.μG νq)
    (hs' : Side k r ε lam h σ w0 Bs.z' Formalism.QuantumDeterminants.cStd u' Bs.π' Bs.μW' Bs.μN Bs.μG νq') :
    ∃ (l : H → Wp) (l' : H → Wq), (JDat.mk H σ w0 l l' : JDat k r Wp Wq).Good Bs ε lam h u u' νq νq' := by
  obtain ⟨l, hl, hbe, -⟩ := hDD hI k r ε lam h H σ w0 Wp Bs.z _ u Bs.π Bs.μW Bs.μN Bs.μG νq hs
  obtain ⟨l', hl', hbe', -⟩ := hDD hI k r ε lam h H σ w0 Wq Bs.z' _ u' Bs.π' Bs.μW' Bs.μN Bs.μG νq' hs'
  exact ⟨l, l', hs, hs', hl, hl', fun x hx y hy => (hbe x hx y hy).2, fun x hx y hy => (hbe' x hx y hy).2⟩
end Formalism.FourierDecayAlt.P.CutBP.Jmu
