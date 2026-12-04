-- Prove2me | solution 1 for Formalism.IndefR.Links.RealDat3.characterisation_of_weak
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:27:26.819531+00:00
-- url     : https://prove2.me/submissions/633c07b7-44de-4c4c-8976-b42bce25a92e

import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_99.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeIndexRange
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Theorems.hex_93.hex_43.Thm_Formalism_IndefR_Links_RealDat_chain_of_weak
import Theorems.hex_5f.hex_f3.Thm_Formalism_IndefR_Links_RealDat_thP_of_weak
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull
variable (D) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m)
open Formalism.IndefR.Links.RealDat3
variable {D A3} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3)
variable {R F}
namespace Formalism.IndefR.Links.RealDat3
theorem _root_.solution (h : R.WeakCharacterisation F) (e : R.toRealDat.ExAt) : R.Char3 F :=
  ⟨h.base.lev, h.base.grp, h.base.fam, h.inert, h.base.models, RealDat.chain_of_weak h.base.chain e,
    RealDat.thP_of_weak h.base.thP e, h.fullY, h.fullX, h.fullP, h.scal, h.tup, h.phase, h.allPl⟩
end Formalism.IndefR.Links.RealDat3
