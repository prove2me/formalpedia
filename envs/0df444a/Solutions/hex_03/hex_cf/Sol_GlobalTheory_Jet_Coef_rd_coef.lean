-- Prove2me | solution 1 for GlobalTheory.Jet.Coef.rd_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:18:22.701834+00:00
-- url     : https://prove2.me/submissions/763e4e9b-4d64-4497-9792-4de0c0d3820b

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Theorems.hex_1a.hex_86.Thm_GlobalTheory_Jet_Coef_uj_mul
import Theorems.hex_b9.hex_6f.Thm_GlobalTheory_Jet_Coef_der_right
import Theorems.hex_27.hex_a3.Thm_Formalism_REAL_expUJ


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
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDer ε σ V E) {X g : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X)
    (hg : inUJ ε g) (v : V) (y : H) (f : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (hf : ∀ x, inUJ ε x → f x = ⟪y, σ x (v : H)⟫_ℂ) : Rd X f g = ⟪y, σ g (act E X v : V)⟫_ℂ := by
  have hfun : (fun t : ℝ => f (g * NormedSpace.exp ((t : ℂ) • X))) =
      fun t : ℝ => ⟪y, σ (g * NormedSpace.exp ((t : ℂ) • X)) (v : H)⟫_ℂ := by
    funext t
    exact hf _ (uj_mul hg (Formalism.REAL.expUJ n ε X hX t))
  have hd := (((innerSL ℂ y).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) (der_right hσ hD hX hg v)
  show deriv (fun t : ℝ => f (g * NormedSpace.exp ((t : ℂ) • X))) 0 = _
  rw [hfun]
  exact hd.deriv
end GlobalTheory.Jet.Coef
