-- Prove2me | Definitions.hex_1e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTopReadingBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTopReadingBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:06:45.702903+00:00
-- url     : https://prove2.me/theorems/1ede5a1a-e2c8-565e-84ef-7e5eabcd7ba4
-- title:
--   Exists Top Reading Bundle
-- statement:
--   Definitions and structural lemmas for Exists Top Reading Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsTopReadingBundle.lean

import Mathlib
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodSingle
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColsStdOfBWit
import Definitions.hex_4f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTopReadingOfSg
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_e2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelGroupReferenceTupleStatement
import Definitions.hex_c2.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLevelIffTwistedClassStatement
import Definitions.hex_c6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterTwistedClassStatement
import Definitions.hex_d4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTopValueWitnessStatement
import Definitions.hex_22.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneFormExistsHeqStatement
import Definitions.hex_28.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TopValueVanishingUniformStatement
import Definitions.hex_c3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DecoratedLatticeOfAdelicMatrixEqRowPointStatement
import Definitions.hex_38.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchurScalarLemmaStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TopVal
section True
open GlobalTheory.Mem.Col2 GlobalTheory.Core.Rk.Top
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {L : SizeData₂ (I.rec7 l Z)}
  {hT : GatTies (I.rec7 l Z)} {Gi : Formalism.MainNotions.G.Inst (I.rec7 l Z) L} {Gl : Formalism.MainNotions.G.LatInst (I.rec7 l Z)} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX (I.rec7 l Z)} {cX : ExtraC} {ex : Extra (I.rec7 l Z) L hT Gi Gl Kc Yd cX} (W : RealPack ex)
end True
end GlobalTheory.TopVal


