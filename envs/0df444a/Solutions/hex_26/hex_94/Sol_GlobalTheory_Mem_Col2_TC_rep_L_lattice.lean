-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.rep_L_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:22:17.959661+00:00
-- url     : https://prove2.me/submissions/64d5cc65-b964-4939-81b9-997578be3ab2

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
import Definitions.hex_bc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsAtFiniteNonempty
import Definitions.hex_2b.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepAtZeroFree
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_96.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChainsSatisfyConditions
import Theorems.hex_6a.hex_26.Thm_Formalism_L2_Col_Deco_Ok_L_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Col2.TC
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution (u : B.Word) (a : I.ι) (i : ℕ) (c : (I.stp u a i).Cl) :
    Submodule.IsLattice B.fields.E ((I.stp u a i).rep c).1.1.deco.1.L :=
  ((I.stp u a i).rep c).1.1.deco.2.L_lattice
end GlobalTheory.Mem.Col2.TC
