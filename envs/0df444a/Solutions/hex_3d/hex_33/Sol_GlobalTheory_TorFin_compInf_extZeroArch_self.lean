-- Prove2me | solution 1 for GlobalTheory.TorFin.compInf_extZeroArch_self
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:28:19.126531+00:00
-- url     : https://prove2.me/submissions/532d3f4e-1ad7-46a9-95e7-dcc60d784c2e

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_71.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchUnipotentRadicalMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.TorFin
open GlobalTheory.Orb (archMat)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TorFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
theorem solution (w : InfinitePlace F) (e : w.Completion ⊗[F] E) :
    compInf F E w (extZeroArch w e) = e := by
  classical
  induction e using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul a x =>
    change (GlobalTheory.AutFunCompare.evW w (GlobalTheory.AutFunCompare.sgW w a)) ⊗ₜ[F] x = a ⊗ₜ[F] x
    simp only [GlobalTheory.AutFunCompare.evW, GlobalTheory.AutFunCompare.sgW]
    erw [Pi.evalAlgHom_apply, LinearMap.single_apply, Pi.single_eq_same]
