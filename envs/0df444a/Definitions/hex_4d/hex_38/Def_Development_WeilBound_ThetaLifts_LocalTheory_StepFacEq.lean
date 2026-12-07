-- Prove2me | Definitions.hex_4d.hex_38.Def_Development_WeilBound_ThetaLifts_LocalTheory_StepFacEq
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_StepFacEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:57:24.003484+00:00
-- url     : https://prove2.me/theorems/4d38fbb2-022d-5cf3-982b-eaf327a49522
-- title:
--   Step Fac Eq
-- statement:
--   Definitions and structural lemmas for Step Fac Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StepFacEq.lean

import Definitions.hex_d2.hex_5c.Def_Development_WeilBound_ThetaLifts_LocalTheory_MemPolData
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
structure Hyp2 : Prop where
  meas : MeasEx
  floc : FLocB
  bumpA : BumpA
  bumpB : BumpB
  runiq : RealUniq
  unr : UnramifiedMultiplicityOneProportional
  ram : RamifiedMultiplicityOne
  inf : ArchimedeanMultiplicityOne
  ctBZ : CTBigZero
  ctSC : CTSmallCone
  ctBC : CTBigCone
  ctSZ : CTSmallZero
variable {B : Base F E}
def wT (B : Base F E) (X : Chars F E) (s : ℤˣ) (z : ℤ) (v : Pl F) : ℂ :=
  if h : v ∈ B.P then (chrW X.ν (B.τ ⟨v, h⟩) (Units.map (Int.castRingHom _).toMonoidHom s) : ℂ) * eps B.ψ (chrW X.ν (B.τ ⟨v, h⟩)) z else 0
end PositivityTheory.ThKG.Loc
end


