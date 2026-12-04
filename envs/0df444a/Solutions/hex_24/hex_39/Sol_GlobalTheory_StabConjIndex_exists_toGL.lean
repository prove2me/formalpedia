-- Prove2me | solution 1 for GlobalTheory.StabConjIndex.exists_toGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:16:48.383827+00:00
-- url     : https://prove2.me/submissions/96c9dbc9-73cd-4641-8a72-13b3f966789d

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_7c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHeckeOpFullDualLab
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_a8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexMulMeasure
import Definitions.hex_6d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexConjLevelVL
import Theorems.hex_c5.hex_b8.Thm_GlobalTheory_StabConjIndex_mem_UPts_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open MeasureTheory
open GlobalTheory GlobalTheory.StabConjIndex
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
omit [NumberField E]
namespace GlobalTheory.StabConjIndex
theorem _root_.solution {γ : GL (Fin n) (E ⊗[F] v.adicCompletion F)} (h : γ ∈ UPts σ J (v.adicCompletion F)) :
    ∃ g, toGL σ J v g = γ := by
  have e : bc (swap (E := E) v).toRingHom (bc (swap (E := E) v).symm.toRingHom γ) = γ := by
    ext i j
    exact (swap v).apply_symm_apply _
  exact ⟨⟨bc (swap (E := E) v).symm.toRingHom γ, (mem_UPts_swap σ J v _).1 (e.symm ▸ h)⟩, e⟩
end GlobalTheory.StabConjIndex
