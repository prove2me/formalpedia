-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.memSideU_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:20:29.402578+00:00
-- url     : https://prove2.me/submissions/fad965b6-36db-430e-a301-74bd0cc873fa

import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_c8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompanionCrd
import Definitions.hex_77.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MtTwTieStd
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_9d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetIdStdBot
import Definitions.hex_db.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelChoicesStandardTrueColumns
import Theorems.hex_ee.hex_51.Thm_GlobalTheory_Mem_Col2_TC_memLatAt_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) {L : SizeData₂ (I.rec7 l Z)} {hT : GatTies (I.rec7 l Z)} {Gi : G.Inst (I.rec7 l Z) L} {Gl : G.LatInst (I.rec7 l Z)} {K : G.Consts} {Y : DivX (I.rec7 l Z)} {cX : ExtraC} {ex : Extra (I.rec7 l Z) L hT Gi Gl K Y cX} (t : KerEntTied ex) (hOk : I.Ok) (hP : TC.Pins B X) (hS : I.StdKer l Z t) (hpi : ex.errX.piT = X.piT) : t.MemSideU := by
  intro u
  refine ⟨?_, ?_, ?_⟩
  · show (t.O u I.mu0).mt = _
    rw [hS.O.mt u I.mu0, hOk.trueColumnChoices_heckeChar_reference_eq_one, tildeQ_one]
    funext j
    split_ifs
    · exact mul_one _
    · rfl
  · intro i c
    show (t.O u I.mu0).dt i c = _
    rw [hS.O.dt u I.mu0 i c]
    rfl
  · rw [hpi]
    exact memLatAt_std I hOk hP l Z u (t.memObj u) fun i c => hS.O.lat u I.mu0 i c
end GlobalTheory.Mem.Col2.TC
