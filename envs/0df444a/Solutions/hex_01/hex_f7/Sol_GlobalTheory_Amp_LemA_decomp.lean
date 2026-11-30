-- Prove2me | solution 1 for GlobalTheory.Amp.LemA.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:34:36.347054+00:00
-- url     : https://prove2.me/submissions/a6bb53b6-0ce3-479b-aafe-5f5ef2dd138b

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_cd.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LemA
variable {k r : ℕ}
namespace GlobalTheory.Amp.LemA
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} {γ x : Mat k r} (p : Ppos k r z z' γ x) :
    Hpk k r *ᵥ p.1.ofLp = p.1.ofLp ∧ ∃ w ∈ Hcom k r z z' γ, ∃ c : Fin r → ℂ,
      x *ᵥ p.1.ofLp = w + ∑ a, c a • bvec (eI k r a) := by
  obtain ⟨p, h1, h2⟩ := p
  refine ⟨?_, ?_⟩
  · have : (Hpk k r - 1) *ᵥ p.ofLp = 0 := h1
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
  · have : x *ᵥ p.ofLp ∈ Hcom k r z z' γ ⊔ Xsp k r := h2
    obtain ⟨w, hw, ξ, hξ, e⟩ := Submodule.mem_sup.1 this
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hξ
    exact ⟨w, hw, c, e.symm⟩
end GlobalTheory.Amp.LemA
