-- Prove2me | Definitions.hex_b4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalThetaPairExistence
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalThetaPairExistence
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:57:14.527255+00:00
-- url     : https://prove2.me/theorems/b49a6321-56d2-5ecd-ae8a-b40477bf8a45
-- title:
--   Local Theta Pair Existence
-- statement:
--   Definitions and structural lemmas for Local Theta Pair Existence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalThetaPairExistence.lean

import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Hk3
section LatModelAux
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
def intMatSub (n n' : ℕ) : AddSubgroup (Matrix (Fin n') (Fin n) L) where
  carrier := {u | ∀ i j, u i j ∈ Formalism.UG.intL L}
  zero_mem' := fun _ _ => (Formalism.UG.intL L).zero_mem
  add_mem' := by
    intro a b ha hb i j
    exact (Formalism.UG.intL L).add_mem (ha i j) (hb i j)
  neg_mem' := by
    intro a ha i j
    exact (Formalism.UG.intL L).neg_mem (ha i j)
end LatModelAux
end GlobalTheory.Hk3
namespace GlobalTheory.Hk3
section LatModelAux2
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end LatModelAux2
end GlobalTheory.Hk3
namespace GlobalTheory.Hk3
section LatModelAux3
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end LatModelAux3
end GlobalTheory.Hk3
namespace GlobalTheory.Hk3
end GlobalTheory.Hk3


