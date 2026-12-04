-- Prove2me | solution 1 for GlobalTheory.T.exists_fractionalIdeal_mem_iff_smul_mem_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:33:15.678166+00:00
-- url     : https://prove2.me/submissions/166bfebb-a387-4eb2-ba59-fc208c5d984e

import Mathlib
import Definitions.hex_29.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFractionalIdealSmulMemLattice
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFractionalIdealSmulMemLatticeStatement
import Theorems.hex_76.hex_46.Thm_GlobalTheory_exists_fractionalIdeal_smul_mem_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (L : Submodule (𝓞 E) (Fin n → E)), L.IsLattice E →
    ∀ x : Fin n → E, x ≠ 0 → ∃ 𝔟 : FractionalIdeal (𝓞 E)⁰ E, ∀ s : E, s ∈ 𝔟 ↔ s • x ∈ L := by
  first | exact @GlobalTheory.exists_fractionalIdeal_smul_mem_lattice | exact GlobalTheory.exists_fractionalIdeal_smul_mem_lattice | (intros; apply GlobalTheory.exists_fractionalIdeal_smul_mem_lattice <;> assumption)
end _root_.GlobalTheory.T
