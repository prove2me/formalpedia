-- Prove2me | solution 1 for GlobalTheory.T.hermitianData_with_term_single_orbit_primeTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:51:42.844593+00:00
-- url     : https://prove2.me/submissions/db78436b-c661-42b9-8f52-efeba2000206

import Mathlib
import Definitions.hex_41.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDataWithTermSingleOrbitPrimeTo
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_8d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDataWithTermSingleOrbitPrimeToStatement
import Theorems.hex_75.hex_a5.Thm_GlobalTheory_FlagUnipotent_main
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_FrameGram_main
import Theorems.hex_b0.hex_2d.Thm_GlobalTheory_FrameLevel_main
import Theorems.hex_2d.hex_66.Thm_GlobalTheory_HL_CompLat_main
import Theorems.hex_c5.hex_55.Thm_GlobalTheory_HL_ComplAct_main
import Theorems.hex_fd.hex_36.Thm_GlobalTheory_HL_CoordGood_main
import Theorems.hex_2a.hex_e7.Thm_GlobalTheory_HL_FrameStabLat_main
import Theorems.hex_03.hex_9e.Thm_GlobalTheory_HL_Gluing_main
import Theorems.hex_b9.hex_9d.Thm_GlobalTheory_HL_PrimeToOrbit_main
import Theorems.hex_92.hex_4f.Thm_GlobalTheory_HL_StabConj_main
import Theorems.hex_5a.hex_30.Thm_GlobalTheory_HL_UnimodSplit_main
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_c5.hex_42.Thm_GlobalTheory_PowMulMemOrder_main
import Theorems.hex_43.hex_3e.Thm_GlobalTheory_PowSmulMem_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ (k : ℕ) (P : FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (theta M) → P.PrimeTo → ∀ (d d' : Datum P) (t t' : Term V M r), IsTermOver P d t → IsTermOver P d' t' → Datum.Rel d d' := by
  first | exact @GlobalTheory.HL.PrimeToOrbit.main | exact GlobalTheory.HL.PrimeToOrbit.main | (intros; apply GlobalTheory.HL.PrimeToOrbit.main <;> assumption)
end _root_.GlobalTheory.T
