-- Prove2me | solution 1 for GlobalTheory.T.pointConj_mem_congruenceSubgroup_of_congr_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:01:30.651251+00:00
-- url     : https://prove2.me/submissions/cd64b077-a3dd-415a-8d31-e7a6f635ff65

import Mathlib
import Definitions.hex_b0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PointConjMemCongruenceSubgroupOfCongrLattice
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PointConjMemCongruenceSubgroupOfCongrLatticeStatement
import Theorems.hex_54.hex_81.Thm_GlobalTheory_PointLattice_conj_mem_Kg_of_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst) (x a : I.GA) (g : ℕ) (γ : GL (Fin I.n) I.E), I.fmat a.2 = (γ : Matrix (Fin I.n) (Fin I.n) I.E).map (Formalism.UG.inclE (F := I.F) (Af I.F)) → (∀ y ∈ lamX I x, ∃ z ∈ lamX I x, ((γ : Matrix (Fin I.n) (Fin I.n) I.E) - 1) *ᵥ y = (g : I.E) • z) → (∀ y ∈ lamX I x, ((γ⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ y ∈ lamX I x) → (x⁻¹ * a * x).2 ∈ I.Kg g := by
  first | exact @GlobalTheory.PointLattice.conj_mem_Kg_of_congr | exact GlobalTheory.PointLattice.conj_mem_Kg_of_congr | (intros; apply GlobalTheory.PointLattice.conj_mem_Kg_of_congr <;> assumption)
end _root_.GlobalTheory.T
