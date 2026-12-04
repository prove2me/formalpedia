-- Prove2me | Definitions.hex_6d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexConjLevelVL
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexConjLevelVL
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T13:59:30.069132+00:00
-- url     : https://prove2.me/theorems/6dd7d9c8-9653-5c87-8284-b35266548391
-- title:
--   Rel Index Conj Level VL
-- statement:
--   Definitions and structural lemmas for Rel Index Conj Level VL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelIndexConjLevelVL.lean

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_7c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHeckeOpFullDualLab
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_a8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexMulMeasure
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp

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
namespace GlobalTheory.StabConjIndex
section Transport
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
noncomputable def swap : (v.adicCompletion F ⊗[F] E) ≃+* (E ⊗[F] v.adicCompletion F) :=
  (Algebra.TensorProduct.comm F _ _).toRingEquiv
noncomputable def toGL : GlobalTheory.AdelicU.GLoc σ J v →* GL (Fin n) (E ⊗[F] v.adicCompletion F) :=
  (bc (swap (E := E) v).toRingHom).comp (GlobalTheory.AdelicU.matHom _ σ J)
end Transport
end GlobalTheory.StabConjIndex


