-- Prove2me | solution 1 for GlobalTheory.StabClassCount.smul_act_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:50:29.291108+00:00
-- url     : https://prove2.me/submissions/c1287521-66e8-46af-be0c-4b44f61dfd81

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationLatticeStatement
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountFiniteIndexSubgroupsStatement
import Definitions.hex_87.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountLatticeStabilizers
import Theorems.hex_c2.hex_d9.Thm_GlobalTheory_StabClassCount_act_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.StabClassCount
variable {ι A G : Type} [AddCommGroup A] [Group G] {V : ι → Type} [∀ i, AddCommGroup (V i)]
  (Λ : ∀ i, AddSubgroup (V i)) (φ : ∀ i, A →+ V i) (ρ : ∀ i, G →* AddMonoid.End (V i)) (m : ℕ)
namespace GlobalTheory.StabClassCount
theorem _root_.solution (i : ι) (g : G) (z : V i) : m • ρ i g (m • ρ i g⁻¹ z) = m ^ 2 • z := by
  rw [map_nsmul, act_inv, smul_smul, sq]
end GlobalTheory.StabClassCount
