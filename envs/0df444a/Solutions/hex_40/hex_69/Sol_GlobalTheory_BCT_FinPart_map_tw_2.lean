-- Prove2me | solution 2 for GlobalTheory.BCT.FinPart.map_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:46:25.290857+00:00
-- url     : https://prove2.me/submissions/f0639fbd-bcba-4c0b-9002-8a5b7f71478c

import Mathlib
import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryFinitePartMulInjectiveRange
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.FinPart
open GlobalTheory.DefU.ClassFin
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
namespace GlobalTheory.BCT.FinPart
theorem _root_.solution (p : R →+* S) (c : R →+* R) (d : S →+* S) (h : ∀ y, p (c y) = d (p y)) (g : GL (Fin n) R) :
    GeneralLinearGroup.map p (tw n c g) = tw n d (GeneralLinearGroup.map p g) := by
  apply Units.ext
  ext i j
  exact h _
end GlobalTheory.BCT.FinPart
