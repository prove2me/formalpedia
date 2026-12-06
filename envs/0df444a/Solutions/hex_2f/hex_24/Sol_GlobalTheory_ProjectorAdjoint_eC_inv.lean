-- Prove2me | solution 1 for GlobalTheory.ProjectorAdjoint.eC_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:19:00.108454+00:00
-- url     : https://prove2.me/submissions/064ef32c-8041-48a0-9b68-fa39d08ac390

import Mathlib
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsAdelicChain
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_1a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevChiFlagLEqOne
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfAdjointIdempotentPosType
import Definitions.hex_ab.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLiftFlagGroupInv
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_8e.hex_c2.Thm_GlobalTheory_GoodLatCompare_goodSeriesIdempotent_central_idempotent
import Theorems.hex_d4.hex_ba.Thm_GlobalTheory_RowLev_GroupAlgPos_isSA_central
import Theorems.hex_cd.hex_21.Thm_GlobalTheory_RowLev_Red_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ProjectorAdjoint
open Formalism.IndefR.Lev
namespace GlobalTheory.ProjectorAdjoint
theorem _root_.solution {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (hr : R.grp_record) (g : G) :
    RealDat.eC (A := A) D.what₂.embLL g⁻¹ = star (RealDat.eC (A := A) D.what₂.embLL g) := by
  obtain ⟨eR, _, _, h, _⟩ := hr
  have : Finite (G0g D.nd) := Finite.of_equiv G eR.toEquiv
  obtain ⟨h1, h2⟩ := GlobalTheory.GoodLatCompare.goodSeriesIdempotent_central_idempotent D
  unfold RealDat.eC
  rw [h, h, map_inv]
  exact GlobalTheory.RowLev.GroupAlgPos.isSA_central _ h2 (fun a => (Subalgebra.mem_center_iff.1 h1 a).symm) _
end GlobalTheory.ProjectorAdjoint
