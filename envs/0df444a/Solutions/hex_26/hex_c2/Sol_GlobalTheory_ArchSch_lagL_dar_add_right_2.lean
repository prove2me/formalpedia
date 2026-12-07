-- Prove2me | solution 2 for GlobalTheory.ArchSch.lagL_dar_add_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T10:16:12.193122+00:00
-- url     : https://prove2.me/submissions/f7c57a6b-b31f-4c71-871e-086b29cd575e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_aa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxLiftMulEqZero
import Definitions.hex_66.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEvIDarboux
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SympVecMulVecXEqZero
import Definitions.hex_ed.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumThreeComm
import Definitions.hex_2b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqTrace
import Definitions.hex_1b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormSwapOfSkew
import Definitions.hex_a9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Decompose
import Definitions.hex_6c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceTraceFormNondegenerate
import Definitions.hex_d0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrAEMixedNondeg
import Definitions.hex_80.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceOrth
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetAdditiveSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
noncomputable section
open GlobalTheory GlobalTheory.ArchSch
variable {F : Type} [Field F] [NumberField F]
theorem solution {κ : Type} [Fintype κ] {V : Type} [AddCommGroup V] [Module (AF F) V]
    {Bf : V → V → AF F} (dd : Darboux Bf κ) (x y w : V) : Bf w (x + y) = Bf w x + Bf w y := by
  simp only [dd.form, map_add, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
  ring
