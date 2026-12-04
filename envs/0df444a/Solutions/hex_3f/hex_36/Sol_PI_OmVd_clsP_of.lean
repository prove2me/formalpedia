-- Prove2me | solution 1 for PI.OmVd.clsP_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:04.291893+00:00
-- url     : https://prove2.me/submissions/0c88b7fe-f0d6-4a81-8fed-e7cec69c351f

import Mathlib
import Definitions.hex_bb.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_CountPOf
import Definitions.hex_6d.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFF
import Definitions.hex_3f.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFInertB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmVd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory PI.OmLocU
  PI.VolStabSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmVd
theorem _root_.solution (a : ℕ) (Y : TupV (E := E) v n a) (hR : RedP σ J ψ v Λ a Y) (hI : FFInertB) (hS : FFSplitB) :
    ClsP σ J ψ v Λ a Y := by
  intro hG ϖ hϖ
  have ha : a ≤ n := hG.2.2.2.2.1
  obtain ⟨k, _, _, hk, h⟩ := hR hG ϖ hϖ
  rcases h with ⟨hη, K, _, _, σ', J', T', hσ, h2, hne, hJ, hJu, hT, hTu, hc⟩ |
    ⟨hη, J', T', hJ, hJu, hT, hTu, hc⟩
  · rw [hc, hI k K σ' hσ h2 hne n a ha J' hJ hJu T' hT hTu, hk]
    unfold prodEtaB qv
    rw [hη]
    push_cast
    rfl
  · rw [hc, hS k n a ha J' hJ hJu T' hT hTu, hk]
    unfold prodEtaB qv
    rw [hη]
    push_cast
    rfl
end PI.OmVd
