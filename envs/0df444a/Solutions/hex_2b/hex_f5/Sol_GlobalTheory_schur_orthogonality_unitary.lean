-- Prove2me | solution 1 for GlobalTheory.schur_orthogonality_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:25:18.607284+00:00
-- url     : https://prove2.me/submissions/1ea2f08c-2bae-4ea7-a730-d6166e262b1e

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_77.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalarStatement
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Theorems.hex_f2.hex_93.Thm_GlobalTheory_SchurOrth_schur_orthogonality
import Theorems.hex_9d.hex_da.Thm_Formalism_REAL_continuous_coeMatrix
import Theorems.hex_26.hex_62.Thm_Formalism_REAL_indefinite_unitary_unimodular
import Theorems.hex_f4.hex_3c.Thm_Formalism_REAL_invInvariant_of
import Theorems.hex_ce.hex_8b.Thm_UpperTheory_Reformulated_B_InvolutionInvariants_invInvariant_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix MeasureTheory
open scoped InnerProductSpace
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsURepOn (UJset ε) σ → IsIrredOn (UJset ε) σ → IsSqIntOn ε σ → ∃ d : ℝ, IsFdeg (Formalism.REAL.muG ε) σ d := by
  intro n ε H _ _ _ _ σ hU hirr hsq
  obtain ⟨⟨h1, hmul⟩, hiso, hcont⟩ := hU
  have hmem : ∀ g : Formalism.REAL.UJ ε, umat g ∈ UJset ε := fun g => g.2
  let π : Formalism.REAL.UJ ε →* (H →L[ℂ] H) :=
    { toFun := fun g => σ (umat g)
      map_one' := h1
      map_mul' := fun a b => hmul _ (hmem a) _ (hmem b) }
  haveI : (Formalism.REAL.muG ε).IsMulRightInvariant := ⟨fun g => Formalism.REAL.indefinite_unitary_unimodular n ε g⟩
  haveI : (Formalism.REAL.muG ε).IsInvInvariant :=
    ⟨Formalism.REAL.invInvariant_of Formalism.REAL.indefinite_unitary_unimodular n ε⟩
  exact SchurOrth.schur_orthogonality (μ := Formalism.REAL.muG ε) π (fun g v => hiso _ (hmem g) v)
    (fun v => (hcont v).comp_continuous (Formalism.REAL.continuous_coeMatrix ε) hmem)
    (fun S hS hst => hirr S hS fun g hg v hv => hst (Formalism.REAL.indefiniteUnitaryMk ε g hg) v hv) hsq
end GlobalTheory
