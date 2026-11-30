-- Prove2me | Definitions.hex_1b.hex_f7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:26:09.87133+00:00
-- url     : https://prove2.me/theorems/1bf7ecc0-5dbe-5f60-9aaf-e257d1df22e0
-- title:
--   Dz Gen Vec
-- statement:
--   Definitions and structural lemmas for Dz Gen Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenVec.lean

import Mathlib
import Definitions.hex_05.hex_b1.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenDefs
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Definitions.hex_ae.hex_50.Def_Development_DiscreteGroups_GlobalIrreducibility_ValuationUnitriLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
namespace DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
def dl (p : parab k (eOne m)) : ℂˣ := deltaHalf k (fun _ : Fin m => Fin 1) (leviProj k (eOne m) p)
variable (S : Subgroup (GL (Fin m) k))
def InCell (g : GL (Fin m) k) : Prop := ∃ p : parab k (eOne m), ∃ y ∈ S, g = (p : GL (Fin m) k) * wRev k m * y
open Classical in

def cellFun (g : GL (Fin m) k) : ℂ := if h : InCell S g then (dl h.choose : ℂ) else 0
variable {S}
end DiscreteGroups.sglob.DzType


