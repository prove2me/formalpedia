-- Prove2me | solution 1 for GlobalTheory.ChainScalar.lev_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:00:44.053188+00:00
-- url     : https://prove2.me/submissions/0f498ae3-79a1-4c6f-b729-76d0595f777f

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicityInnerProductUnitTwistedRightTranslat
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_1a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevChiFlagLEqOne
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_49.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarMapMulRightOfMemCompactSubgroup
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockDetSingleBlockSecondEqOneOfLe
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
import Definitions.hex_7d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionOnAdelicFunctionsEqZeroOfNoLift
import Theorems.hex_f8.hex_e1.Thm_GlobalTheory_ChainScalar_rank_zeroth_component_eq
import Theorems.hex_3e.hex_4f.Thm_Formalism_L2_DIV_mem_lev
import Theorems.hex_dc.hex_b5.Thm_Formalism_L2_DIV_mem_parLev
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_67.hex_f6.Thm_GlobalTheory_mem_blockTriangular_singleBlock_of_le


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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainScalar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
namespace GlobalTheory.ChainScalar
theorem _root_.solution (t : T) : lev D.sp.cm (Yc D 0).gram (R.βY 0) (R.datYt t 0 R.triv) =
    lev D.sp.cm (Yc D 0).gram (R.βY 0) (R.dat0 R.triv) := by
  ext x
  rw [Formalism.L2.DIV.mem_lev, Formalism.L2.DIV.mem_lev, Formalism.L2.DIV.mem_parLev, Formalism.L2.DIV.mem_parLev]
  constructor
  · rintro ⟨⟨h1, h2, h3, _⟩, h5⟩
    exact ⟨⟨h1, h2, h3, fun PP _ => mem_blockTriangular_singleBlock_of_le (r := D.R.r) rank_zeroth_component_eq.le _⟩, h5⟩
  · rintro ⟨⟨h1, h2, h3, _⟩, h5⟩
    exact ⟨⟨h1, h2, h3, fun PP _ => mem_blockTriangular_singleBlock_of_le (r := D.R.r) rank_zeroth_component_eq.le _⟩, h5⟩
end GlobalTheory.ChainScalar
