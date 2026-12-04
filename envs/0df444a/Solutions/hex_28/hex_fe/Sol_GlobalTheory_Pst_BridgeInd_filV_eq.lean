-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeInd.filV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:45:58.751857+00:00
-- url     : https://prove2.me/submissions/075969d2-a9be-484a-a87f-676d77a81f34

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Pst Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.Pst
open GlobalTheory.Pst.BridgeInd
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
namespace GlobalTheory.Pst.BridgeInd
theorem _root_.solution (K K' : FinExt l) (a : ℤ) :
    FilV (P.PD K) (LL := LL) (V := V) a = FilV (P.PD K') (LL := LL) (V := V) a := by
  have e : ((P.PD K).Fil a).restrictScalars ℚ_[l] = ((P.PD K').Fil a).restrictScalars ℚ_[l] :=
    SetLike.coe_injective (P.PD_Fil K K' a)
  unfold FilV
  rw [e]
end GlobalTheory.Pst.BridgeInd
