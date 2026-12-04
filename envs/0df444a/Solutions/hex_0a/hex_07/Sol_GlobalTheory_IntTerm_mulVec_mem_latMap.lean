-- Prove2me | solution 1 for GlobalTheory.IntTerm.mulVec_mem_latMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:23:40.551131+00:00
-- url     : https://prove2.me/submissions/98a94d3f-8b5a-4330-972c-62b9e085e10a

import Mathlib
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndepOfGqNeZero
import Definitions.hex_5c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMassConst
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable [NumberField E] {σ : E →+* E} {n r : ℕ} {J s : Matrix (Fin n) (Fin n) E}
  {P P' : Matrix (Fin n) (Fin (r + 1)) E} {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Λ M : Submodule (𝓞 E) (Fin n → E)}
omit [NumberField E]
namespace GlobalTheory.IntTerm
theorem _root_.solution (hs : IsUnit s.det) (x : Fin n → E) : s *ᵥ x ∈ latMap s M ↔ x ∈ M :=
  ⟨fun ⟨w, hw, e⟩ => Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hs) e ▸ hw,
    fun h => ⟨x, h, rfl⟩⟩
end GlobalTheory.IntTerm
