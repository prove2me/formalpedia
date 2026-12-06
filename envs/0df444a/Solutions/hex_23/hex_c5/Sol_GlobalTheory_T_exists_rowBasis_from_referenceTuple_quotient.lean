-- Prove2me | solution 1 for GlobalTheory.T.exists_rowBasis_from_referenceTuple_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:43:04.399897+00:00
-- url     : https://prove2.me/submissions/7e466539-f82a-4ca4-b30f-97851c7df281

import Mathlib
import Definitions.hex_06.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowBasisFromReferenceTupleQuotient
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_de.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowBasisFromReferenceTupleQuotientStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_36.hex_c6.Thm_GlobalTheory_Mem_R3_Rw_rrT_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd), Pins R F cG → Holds R F → ∀ (y : Hd R.toRealDat) (b : Bool) (E : Hs) (jE : E.T →ₗ[ℂ] (y.C F.lv2).Amb 0), Function.Injective jE → LinearMap.range jE = (y.C F.lv2).EEc b → ∃ n c Xo, RrT F y b jE n c Xo := by
  first | exact @GlobalTheory.Mem.R3.Rw.rrT_exists | exact GlobalTheory.Mem.R3.Rw.rrT_exists | (intros; apply GlobalTheory.Mem.R3.Rw.rrT_exists <;> assumption)
end _root_.GlobalTheory.T
