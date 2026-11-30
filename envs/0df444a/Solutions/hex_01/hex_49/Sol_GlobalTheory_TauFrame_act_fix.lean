-- Prove2me | solution 1 for GlobalTheory.TauFrame.act_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:48:03.813777+00:00
-- url     : https://prove2.me/submissions/36a910fa-8ee5-4dee-8bb7-218355ca7e9a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_ba.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.TauFrame
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TauFrame
theorem _root_.solution {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} (ha : IsActC act)
    {F : IntermediateField ℚ_[l] (Om l)} {σ : GQ l} (hσ : σ ∈ F.fixingSubgroup)
    {y : PadicComplex l} (hy : y ∈ subC F) : act σ y = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  have h1 := ha.1 σ x
  have h2 : σ x = x := hσ ⟨x, hx⟩
  rw [h2] at h1
  exact h1
end GlobalTheory.TauFrame
