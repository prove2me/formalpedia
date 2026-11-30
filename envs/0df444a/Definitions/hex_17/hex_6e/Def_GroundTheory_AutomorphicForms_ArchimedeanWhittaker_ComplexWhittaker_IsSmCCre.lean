-- Prove2me | Definitions.hex_17.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_IsSmCCre
-- name    : GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_IsSmCCre
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:19:55.593099+00:00
-- url     : https://prove2.me/theorems/176e2e5c-3dbb-51d7-b911-1fcd631d6d62
-- title:
--   Is Sm CCre
-- statement:
--   Definitions and structural lemmas for Is Sm CCre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/IsSmCCre.lean

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Theorems.hex_22.hex_fc.Thm_GroundTheory_Automorphic_ArchWhittakerC_hGL2C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.ArchWhittakerC
open Matrix Complex
open scoped Matrix.Norms.L2Operator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep GL2C H)
noncomputable abbrev πC : BanachRep GL2C H := BanachRep.ofUnitary σ
abbrev IsSmC (v : H) : Prop := hGL2C.IsSmoothVector (πC σ) v
noncomputable abbrev dπC (X : gl2C) (v : H) : H := hGL2C.derivOp (πC σ) X v
noncomputable def Eop (v : H) : H := (1 / 2 : ℂ) • (dπC σ lK0 v - I • dπC σ lK1 v)
noncomputable def Fop (v : H) : H := -(1 / 2 : ℂ) • (dπC σ lK0 v + I • dπC σ lK1 v)
noncomputable def eU (a b : Fin 2) : gl2C := ⟨Matrix.single a b 1, Submodule.mem_top⟩
noncomputable def eUi (a b : Fin 2) : gl2C := ⟨Matrix.single a b I, Submodule.mem_top⟩
noncomputable def Cre (v : H) : H :=
  ∑ a : Fin 2, ∑ b : Fin 2,
    (dπC σ (eU a b) (dπC σ (eU b a) v) - dπC σ (eUi a b) (dπC σ (eUi b a) v))
noncomputable def Cim (v : H) : H :=
  ∑ a : Fin 2, ∑ b : Fin 2,
    (dπC σ (eU a b) (dπC σ (eUi b a) v) + dπC σ (eUi a b) (dπC σ (eU b a) v))
end GroundTheory.Automorphic.ArchWhittakerC


