-- Prove2me | solution 1 for GlobalTheory.HolRead.baseDict_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T19:05:08.367508+00:00
-- url     : https://prove2.me/submissions/f9a68492-7cdd-460b-ba40-7bc3d1c45dbd

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_51.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOfCountableCommutatorsUnitary
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_bc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDictionaryExistsGoodEmbedding
import Theorems.hex_d4.hex_28.Thm_GlobalTheory_HolRead_baseDict_of_frames
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_4e.hex_49.Thm_GlobalTheory_SmoothForms_RealPts_tauE_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead
variable {D : D7}
namespace GlobalTheory.HolRead
theorem _root_.solution : ∀ (D : D7) (T : CoreJ D), LawsJ T → ∀ j, InR D j → ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ → ∀ θ : InfFam D, IsInfFam θ → ∃ (hr : (T.V j σ).rank = D.R.r) (x₀ : D.what₂.Tau → Matrix (Fin (T.V j σ).rank) (Fin (T.V j σ).rank) ℂ), BaseDict θ (T.V j σ) hr (T.U j σ).X (T.dict j σ) (T.Kf j σ) x₀ := by
  intro D T h j hj σ hσ θ hθ
  obtain ⟨th, hr, hth, hD⟩ := h.dictU j hj σ hσ
  obtain ⟨hr', hW⟩ := h.modelW j hj σ hσ
  obtain ⟨hr'', g, e, F, ik, φ, th', -, -, hth', -, hL⟩ := h.adPin j hj σ hσ
  have hU := (h.unf j hj σ hσ).2.1
  have hin : ∀ k ρ, tauE D ρ ∈ ((T.U j σ).X k).Ψ := fun k ρ => ((hU k).2 _).2 (h.pins.1.2.2.2 ρ)
  refine ⟨hr, baseDict_of_frames _ hr _ _ _ θ hθ th th' hth hth' (T.x₀ j σ) (fun k τ => ⟨fun hτ => ?_, ?_⟩) hW
    (h.familyUniformisationBasePointOrthogonal j hj σ hσ) hD fun g => ?_⟩
  · obtain ⟨ρ, hρ⟩ := (GlobalTheory.SmoothForms.RealPts.tauE_cm D τ).2 (by
      rintro ⟨ρ, hρ⟩
      exact (((T.U j σ).X k).cmType τ).1 hτ (hρ ▸ hin k ρ))
    exact ⟨ρ, hρ.symm⟩
  · rintro ⟨ρ, rfl⟩
    exact hin k ρ
  · obtain ⟨γ, hγ, -, -, H⟩ := hL g
    exact ⟨γ, hγ, H⟩
end GlobalTheory.HolRead
