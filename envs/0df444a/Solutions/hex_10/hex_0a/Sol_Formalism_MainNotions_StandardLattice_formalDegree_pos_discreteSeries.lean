-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.formalDegree_pos_discreteSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:09:38.709304+00:00
-- url     : https://prove2.me/submissions/ade0935f-3c4e-498b-862a-f3586c7b23e1

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_56.hex_a4.Thm_Formalism_MainNotions_StandardLattice_formal_degree_of_eq
import Theorems.hex_16.hex_53.Thm_Formalism_MainNotions_StandardLattice_isFormalDegree_smul_measure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open Formalism.MainNotions.S MeasureTheory
open scoped InnerProductSpace
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (hS : NonvanishingBesselPeriod D) (N : ℕ) (ε : Fin N → Bool) (lam : Fin N → ℝ)
    (hlam : Formalism.QuantumDeterminants.IsHCParam lam) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)) (hDS : IsDS ε lam σ) (w : H) (hw : w ≠ 0) :
    0 < fdegOf ((D.s.cdScale N ε : ENNReal) • Formalism.REAL.muG ε) σ w := by
  have : CompleteSpace H := hDS.1
  obtain ⟨d, hd⟩ := hS N ε lam hlam H σ hDS
  have h := isFormalDegree_smul_measure _ σ d (D.s.cdScale N ε) (D.s.cdScale_pos N ε) hd
  rw [formal_degree_of_eq _ σ _ h w hw]
  exact h.1
end Formalism.MainNotions.StandardLattice
