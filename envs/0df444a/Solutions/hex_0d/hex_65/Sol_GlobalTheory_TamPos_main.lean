-- Prove2me | solution 1 for GlobalTheory.TamPos.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:44:41.693785+00:00
-- url     : https://prove2.me/submissions/1e4f0fa4-d8db-4783-b7ba-873124a2ddf8

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeIntegralIndex
import Theorems.hex_27.hex_b1.Thm_GlobalTheory_TamPos_lieInt_eq
import Theorems.hex_75.hex_3e.Thm_GlobalTheory_TamPos_locFactor_pos
import Theorems.hex_f9.hex_a3.Thm_GlobalTheory_TamPos_relIndex_ne_zero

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
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
noncomputable section
open GlobalTheory GlobalTheory.TamPos
open ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.TamPos
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (e : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) E), SelfDualLat G Λ → (∀ i, e i ∈ lieLat G Λ) → LinearIndependent (maximalRealSubfield E) e → lieInt (IsCMField.complexConj E).toAlgHom Gᵀ Λ = lieLat G Λ ∧ (Submodule.span (𝓞 (maximalRealSubfield E)) (Set.range e)).toAddSubgroup.relIndex (lieLat G Λ) ≠ 0 ∧ ∀ v, 0 < locFactor E r v := by
  intro E _ _ _ r G Λ e hS he hli
  exact ⟨lieInt_eq G Λ, relIndex_ne_zero G Λ e hS he hli, fun v => locFactor_pos v⟩
end GlobalTheory.TamPos
