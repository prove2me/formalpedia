-- Prove2me | Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgClosed
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T11:03:12.331733+00:00
-- url     : https://prove2.me/theorems/ed7e314c-342f-542f-a8a4-843585923148
-- title:
--   Eq Zero Of Alg Closed
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Alg Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfAlgClosed.lean

import Mathlib
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SectionBaseChangeOfBasis
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IoOverLeftUnique
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestValueEqConstMulReadingSecZ
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b5.hex_5f.Thm_Formalism_L2_Pj_evalAt_mul
import Theorems.hex_9c.hex_83.Thm_Formalism_L2_Pj_evalAt_zero
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_90.hex_f4.Thm_GlobalTheory_CoefChangeCompare_evR_not
import Theorems.hex_25.hex_0e.Thm_GlobalTheory_CoefChangeCompare_evR_of_map
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec
import Theorems.hex_c6.hex_2b.Thm_GlobalTheory_CoefChangeCompare_evR_test
import Theorems.hex_3e.hex_3e.Thm_GlobalTheory_CoefChangeCompare_frBor_map
import Theorems.hex_6e.hex_81.Thm_GlobalTheory_CoefChangeCompare_hasBC_of
import Theorems.hex_4d.hex_46.Thm_GlobalTheory_CoefChangeCompare_map_cancel
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans
import Theorems.hex_00.hex_c6.Thm_GlobalTheory_FieldBCModel_rulBC_one
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_35.hex_38.Thm_GlobalTheory_ModelSum_map_cancel
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.SlopeDesc
open Filter
open scoped ENNReal
section Generic
open GlobalTheory.CompHt
end Generic
open Formalism.L2.Pj NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct GlobalTheory.SecFieldChange GlobalTheory.AllWt GlobalTheory.FieldBC
  GlobalTheory.FieldBCModel GlobalTheory.CompHt GlobalTheory.FlatLine
open GlobalTheory.CoefChangeCompare (Natural FromT ValueWD HasBC map_trans evR_spec evR_not evR_test evR_of_map evR_map
  map_cancel frBor_map hasBC_of)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F)
def rulHom : Rul Xo c →+* Rul Xo c' where
  toFun := rulBC hle
  map_one' := rulBC_one hle
  map_zero' := funext fun p => funext fun y => by
    letI := resAlg hle p.R
    exact evalAt_zero _ _ (y.res hle (fun _ => rfl))
  map_mul' f g := funext fun p => funext fun y => by
    letI := resAlg hle p.R
    exact evalAt_mul _ _ f g (y.res hle (fun _ => rfl))
  map_add' f g := funext fun p => funext fun y => by
    letI := resAlg hle p.R
    exact evalAt_add _ _ f g (y.res hle (fun _ => rfl))
def evAlong {Ω : Type} [Field Ω] [Algebra c.F Ω] (s : c'.F →+* Ω) (hs : ∀ a, s (incF c c' hle a) = algebraMap c.F Ω a)
    (f' : Rul Xo c') (y : FrPt Xo c Ω) : Ω :=
  letI := s.toAlgebra
  evR Xo c' f' (y.ext hle hs)
end GlobalTheory.SlopeDesc


