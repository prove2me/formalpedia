-- Prove2me | Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSpanLocalTensors
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSpanLocalTensors
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:36:16.337105+00:00
-- url     : https://prove2.me/theorems/cf8a5ce8-6a07-50fd-b4e3-80b03def477e
-- title:
--   Schwartz Span Local Tensors
-- statement:
--   Definitions and structural lemmas for Schwartz Span Local Tensors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSpanLocalTensors.lean

import Mathlib
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_9a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRight
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalingOpenSubgroupsFinite
import Definitions.hex_1f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateOpenSubgroupsFinite
import Definitions.hex_99.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartitionOfUnity
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.LiftPair
open scoped Matrix TensorProduct Topology
noncomputable section
namespace GlobalTheory.PureAtPlace
variable {F : Type} [Field F] [NumberField F] (v : Pl F) {κ : Type}
def evT (y : κ → Af F) : κ → Fv F v := fun i => evalV F v (y i)
def sgT (a : κ → Fv F v) : κ → Af F := fun i => singleFin v (a i)
def prT (y : κ → Af F) : κ → Af F := y - sgT v (evT v y)
attribute [local instance] GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
variable (κ) in

def Sp : Submodule ℂ ((κ → Af F) → ℂ) :=
  Submodule.span ℂ {s | ∃ a b, a ∈ SB (κ → Fv F v) ∧ b ∈ SB (κ → Af F) ∧ s = fun y => a (evT v y) * b (prT v y)}
def Good (W : Set (κ → Af F)) : Prop := ∀ s ∈ Sp v κ, W.indicator s ∈ Sp v κ
end GlobalTheory.PureAtPlace
namespace GlobalTheory.PureAtPlace
variable {F : Type} [Field F] [NumberField F] (v : Pl F) {κ : Type}
def restF (f : (κ → mixedEmbedding.mixedSpace F) → ℂ) (b : (κ → Af F) → ℂ) : (κ → AF F) → ℂ :=
  pureA F f (fun y => b (prT v y))
end GlobalTheory.PureAtPlace
namespace GlobalTheory.PureAtPlace
end GlobalTheory.PureAtPlace


