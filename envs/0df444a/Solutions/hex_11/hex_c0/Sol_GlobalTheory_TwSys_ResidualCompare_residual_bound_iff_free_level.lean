-- Prove2me | solution 1 for GlobalTheory.TwSys.ResidualCompare.residual_bound_iff_free_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:53:11.605384+00:00
-- url     : https://prove2.me/submissions/ebd5252e-2eab-4e00-9c55-2feab378bf74

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
import Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
import Theorems.hex_bc.hex_38.Thm_GlobalTheory_TwSys_ResidualCompare_ordBound_zero_iff
import Theorems.hex_97.hex_89.Thm_P2M_GlobalTheory_TwSys_ResidualCompare_atLevel__of_atLevel__814b1a81ae09
import Theorems.hex_a4.hex_90.Thm_P2M_GlobalTheory_TwSys_ResidualCompare_atLevel__of_atLevel__89d9968f03de

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open GlobalTheory.IndefiniteRowSideFullHecke.ResidualBoundAdmissible
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.ResidualCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (bkP : BKPh X)
namespace GlobalTheory.TwSys.ResidualCompare
theorem _root_.solution : ResidualBoundOddPrimes bkP ↔ ∀ (i : X.Tw) (T : Set (X.Sig i)), nu X i = 0 → (∀ s ∈ T, GalHyp bkP i s) →
    ∃ R n M₀ : ℕ, ∀ M, M₀ ≤ M → AtLevel₂ bkP i T R n M := by
  constructor
  · intro h i T hl hT
    obtain ⟨R, n, M₀, hM⟩ := (ordBound_zero_iff bkP i).1 (h i hl) T hT
    exact ⟨R, n, max M₀ 1, fun M hle =>
      atLevel₂_of_atLevel₁ bkP (le_trans (le_max_right _ _) hle) (hM M (le_trans (le_max_left _ _) hle))⟩
  · intro h i hl
    refine (ordBound_zero_iff bkP i).2 fun T hT => ?_
    obtain ⟨R, n, M₀, hM⟩ := h i T hl hT
    exact ⟨R, n, M₀, fun M hle => atLevel₁_of_atLevel₂ bkP (hM M hle)⟩
end GlobalTheory.TwSys.ResidualCompare
