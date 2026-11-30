-- Prove2me | solution 1 for GlobalTheory.Jet.Coef.eword_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:29:03.358772+00:00
-- url     : https://prove2.me/submissions/7b3514ea-f067-444f-96a7-d4b3177977be

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Theorems.hex_58.hex_5e.Thm_GlobalTheory_Jet_Coef_act_cpart
import Theorems.hex_03.hex_cf.Thm_GlobalTheory_Jet_Coef_rd_coef
import Theorems.hex_4a.hex_a0.Thm_Formalism_REAL_cpartMem
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Coef
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.Jet.Coef
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDer ε σ V E) (w : List (Fin n × Fin n)) (v : V) (y : H) :
    ∀ g ∈ UJset ε, Eword ε w (fun x => ⟪y, σ x (v : H)⟫_ℂ) g = ⟪y, σ g (ew E w v : V)⟫_ℂ := by
  induction w with
  | nil =>
    intro g _
    rfl
  | cons p w ih =>
    intro g hg
    have hZ := Formalism.REAL.cpartMem n ε (Matrix.single p.1 p.2 (1 : ℂ))
    have hF : ∀ x, Formalism.REAL.inUJ ε x →
        Formalism.REAL.Eword ε w (fun x => ⟪y, σ x (v : H)⟫_ℂ) x = ⟪y, σ x (Formalism.REAL.ew E w v : V)⟫_ℂ :=
      fun x hx => ih x hx
    have r1 := rd_coef hσ hD hZ.1 hg (Formalism.REAL.ew E w v) y _ hF
    have r2 := rd_coef hσ hD hZ.2.1 hg (Formalism.REAL.ew E w v) y _ hF
    have key : (Formalism.REAL.ew E (p :: w) v : V) =
        act E (Formalism.REAL.cpart1 ε (Matrix.single p.1 p.2 1)) (Formalism.REAL.ew E w v) +
          Complex.I • act E (Formalism.REAL.cpart2 ε (Matrix.single p.1 p.2 1)) (Formalism.REAL.ew E w v) := by
      rw [act_cpart]
      rfl
    show Formalism.REAL.Rd (Formalism.REAL.cpart1 ε (Matrix.single p.1 p.2 1))
        (Formalism.REAL.Eword ε w (fun x => ⟪y, σ x (v : H)⟫_ℂ)) g +
      Complex.I * Formalism.REAL.Rd (Formalism.REAL.cpart2 ε (Matrix.single p.1 p.2 1))
        (Formalism.REAL.Eword ε w (fun x => ⟪y, σ x (v : H)⟫_ℂ)) g = _
    rw [r1, r2, key, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, inner_add_right,
      inner_smul_right]
end GlobalTheory.Jet.Coef
