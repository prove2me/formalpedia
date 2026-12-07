-- Prove2me | Definitions.hex_b1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubledWeilSplitPlaceVacuumEigenfunction
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubledWeilSplitPlaceVacuumEigenfunction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:23:47.549055+00:00
-- url     : https://prove2.me/theorems/b118fbe0-69be-58f4-838a-4e06df358c74
-- title:
--   Doubled Weil Split Place Vacuum Eigenfunction
-- statement:
--   Definitions and structural lemmas for Doubled Weil Split Place Vacuum Eigenfunction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubledWeilSplitPlaceVacuumEigenfunction.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_2d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryElementActsLocalOperatorAtPlace
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_db.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemAdelicSchwartzSpaceNumberFieldOfMem
import Definitions.hex_1e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorLatticeStabiliserRightPreservesVacuu
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_79.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergEigenLatticePointAtPlaceLocalIdentity
import Definitions.hex_d6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalImageLatticeSupportedAtPlace
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeLocalDarbouxCoordsBounded
import Definitions.hex_b0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalSubgroupFirstProjEqAnnihilator
import Definitions.hex_3c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergEigenProportionalLocalField
import Definitions.hex_27.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatAtVSelfDual
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.DblVacAny
section Alg
variable {R : Type} [CommRing R] {E : Type} [CommRing E] [Algebra R E] (c : E →ₐ[R] E)
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
end Alg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def latDbl {n d : ℕ} (X : Spc F E n) (Y : Spc F E d) (v : Pl F) :
    AddSubgroup (Matrix (Fin n) (Fin d ⊕ Fin d) (AE F E)) where
  carrier := {z | z.toCols₁ ∈ latAtV X Y v ∧ z.toCols₂ ∈ latAtV X Y v}
  zero_mem' := ⟨(latAtV X Y v).zero_mem, (latAtV X Y v).zero_mem⟩
  add_mem' := fun ha hb => ⟨(latAtV X Y v).add_mem ha.1 hb.1, (latAtV X Y v).add_mem ha.2 hb.2⟩
  neg_mem' := fun ha => ⟨(latAtV X Y v).neg_mem ha.1, (latAtV X Y v).neg_mem ha.2⟩
end GlobalTheory.DblVacAny
end


