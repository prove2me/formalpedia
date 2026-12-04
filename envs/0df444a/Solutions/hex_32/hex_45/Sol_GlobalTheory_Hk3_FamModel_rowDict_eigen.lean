-- Prove2me | solution 1 for GlobalTheory.Hk3.FamModel.rowDict_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:17:18.124733+00:00
-- url     : https://prove2.me/submissions/07848849-aa72-4c82-8b7b-51dc5520bed8

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdAllAway
import Definitions.hex_64.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotGoodGenericSign
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.FamModel
open Formalism.L2.Col
open Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m)
variable {A3} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.Hk3.FamModel
theorem _root_.solution {R : RealDat3 D A3 Ks} {t : T} {pl cX c0} (H : RowDict R t pl cX c0) (h)
    (hh : IsOpsX R.toRealDat t h) (x) (s : (A3.rowI t).OpIx → D.what₂.LL) (hx : ∀ i, (A3.rowI t).opAll i x = s i • x) (i) :
    h (pl i) (cX i) (R.jX t x) = D.what₂.embLL (s i) • R.jX t x := by
  exact (H.op h hh i x).symm.trans ((congrArg (R.jX t) (hx i)).trans (map_smulₛₗ (R.jX t) (s i) x))
end GlobalTheory.Hk3.FamModel
