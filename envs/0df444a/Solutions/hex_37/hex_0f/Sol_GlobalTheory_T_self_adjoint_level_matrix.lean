-- Prove2me | solution 1 for GlobalTheory.T.self_adjoint_level_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:43:26.825268+00:00
-- url     : https://prove2.me/submissions/d31aa831-4dff-4bf9-9494-7a71cbd90eec

import Mathlib
import Definitions.hex_ab.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfAdjointLevelMatrix
import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_5b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfAdjointLevelMatrixStatement
import Theorems.hex_c7.hex_a6.Thm_GlobalTheory_TamUnf_finSU_mat_iff_isSA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E),
    (∀ k : finSU (IsCMField.complexConj E).toAlgHom Gᵀ,
      IsSA G ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ k.1 :
        GL (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) :
        Matrix (Fin r) (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E))) ∧
    ∀ g : Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E), IsSA G g →
      ∃ k : finSU (IsCMField.complexConj E).toAlgHom Gᵀ,
        ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E)) (IsCMField.complexConj E).toAlgHom Gᵀ k.1 :
          GL (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) :
          Matrix (Fin r) (Fin r) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af (maximalRealSubfield E) ⊗[maximalRealSubfield E] E)) = g := by
  first | exact @GlobalTheory.TamUnf.finSU_mat_iff_isSA | exact GlobalTheory.TamUnf.finSU_mat_iff_isSA | (intros; apply GlobalTheory.TamUnf.finSU_mat_iff_isSA <;> assumption)
end _root_.GlobalTheory.T
