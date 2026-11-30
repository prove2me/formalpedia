-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.MI.std_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:14:23.736932+00:00
-- url     : https://prove2.me/submissions/7b3aabe0-f511-43a9-97e2-640d46ad2adf

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_4d.hex_de.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_ClassRepsDefinite
import Definitions.hex_df.hex_21.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassBasic
import Definitions.hex_40.hex_22.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralClass
import Theorems.hex_97.hex_f6.Thm_Formalism_MainNotions_Gaps_MI_stdForm_isSymm
import Theorems.hex_c0.hex_6e.Thm_P2M_Formalism_MainNotions_Gaps_MI_stdLat_isLattice__850047ddd9c3
import Theorems.hex_58.hex_c9.Thm_Formalism_MainNotions_Gaps_MI_stdForm_def
import Theorems.hex_fe.hex_c7.Thm_Formalism_HermitianLatticesTheory_massBasic
import Theorems.hex_b2.hex_ee.Thm_Formalism_ThetaLiftIndependence_classRepsDefinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
variable (K : Type) [Field K] [NumberField K] [StarRing K]
variable (hc : ∀ (φ : K →+* ℂ) (a : K), φ (star a) = starRingEnd ℂ (φ a))
include hc
namespace Formalism.MainNotions.Gaps.MI
theorem _root_.solution (n : ℕ) :
    (∃ s, Formalism.ThetaLiftIndependence.IsClassReps (stdForm K n) (stdLat K n) s) ∧
    (∀ s, Formalism.ThetaLiftIndependence.IsClassReps (stdForm K n) (stdLat K n) s →
      Formalism.HermitianLatticesTheory.mass (stdForm K n) (stdLat K n) =
        ∑ M ∈ s, ((Nat.card (Formalism.ThetaLiftIndependence.autL (stdForm K n) M) : ℕ) : ℝ)⁻¹) ∧
    (∀ M ∈ Formalism.HermitianLatticesTheory.genus (stdForm K n) (stdLat K n),
      0 < Nat.card (Formalism.ThetaLiftIndependence.autL (stdForm K n) M)) ∧
    0 < Formalism.HermitianLatticesTheory.mass (stdForm K n) (stdLat K n) := by
  have hS := stdForm_isSymm K n
  have hD : ∀ x : Fin n → K, x ≠ 0 → 0 < Algebra.trace ℚ K (stdForm K n x x) :=
    stdForm_def K hc n
  have hL := stdLat_isLattice' K n
  obtain ⟨h1, h2, h3⟩ :=
    Formalism.HermitianLatticesTheory.massBasic K (Fin n → K) (stdForm K n) hS hD (stdLat K n) hL
  obtain ⟨-, h4, -⟩ :=
    Formalism.ThetaLiftIndependence.classRepsDefinite K (Fin n → K) (stdForm K n) hS hD (stdLat K n) hL
  refine ⟨h1, h2, ?_, h3⟩
  intro M hM
  obtain ⟨m, hm, hw⟩ := h4 M hM
  unfold Formalism.ThetaLiftIndependence.latWt at hw
  have e1 : ((Nat.card (Formalism.ThetaLiftIndependence.autL (stdForm K n) M) : ℕ) : ℂ) = (m : ℂ) := inv_injective hw
  have e2 : Nat.card (Formalism.ThetaLiftIndependence.autL (stdForm K n) M) = m := by exact_mod_cast e1
  rw [e2]
  exact hm
end Formalism.MainNotions.Gaps.MI
