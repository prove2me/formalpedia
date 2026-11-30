-- Prove2me | solution 1 for GlobalTheory.CMVal.PicFin.finiteIndex_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:25:57.672147+00:00
-- url     : https://prove2.me/submissions/a7fcb8ec-23c3-4af9-b0ce-43f61fb6b0f9

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Theorems.hex_d0.hex_34.Thm_GlobalTheory_CMVal_PicFin_mem_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.PicFin
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.PicFin
theorem _root_.solution : ((intR E).toSubmonoid.units ⊔ princ : Subgroup (Af E)ˣ).FiniteIndex := by
  classical
  let g : (Af E)ˣ →* ClassGroup (𝓞 E) := (ClassGroup.mk E).comp (GlobalTheory.Mem.UnitIndex.idealHom E).toHomUnits
  have : g.ker.FiniteIndex := Subgroup.finiteIndex_ker _
  refine Subgroup.finiteIndex_of_le (H := g.ker) fun a ha => ?_
  have h1 : ClassGroup.mk E ((GlobalTheory.Mem.UnitIndex.idealHom E).toHomUnits a) = 1 := ha
  rw [ClassGroup.mk_eq_one_iff] at h1
  obtain ⟨x, hx⟩ := (FractionalIdeal.isPrincipal_iff _).1 h1
  exact mem_sup hx
end GlobalTheory.CMVal.PicFin
