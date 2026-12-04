-- Prove2me | Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemBoundedAdeles
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemBoundedAdeles
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:45:12.889295+00:00
-- url     : https://prove2.me/theorems/814b919d-9f4a-5a04-a1a1-47d397c8afd4
-- title:
--   Conj Mem Bounded Adeles
-- statement:
--   Definitions and structural lemmas for Conj Mem Bounded Adeles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemBoundedAdeles.lean

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
namespace GlobalTheory.CAConjBdd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def embComp (σ : E →ₐ[F] E) {w : InfinitePlace F} (τ : EmbOver E w) : EmbOver E w :=
  ⟨τ.1.comp (σ : E →+* E), by
    rw [RingHom.comp_assoc, show ((σ : E →+* E).comp (algebraMap F E)) = algebraMap F E from
      RingHom.ext fun x => σ.commutes x]; exact τ.2⟩
end GlobalTheory.CAConjBdd


