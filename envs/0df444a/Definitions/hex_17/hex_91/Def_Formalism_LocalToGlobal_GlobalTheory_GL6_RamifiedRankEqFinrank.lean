-- Prove2me | Definitions.hex_17.hex_91.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedRankEqFinrank
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedRankEqFinrank
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T09:10:35.031143+00:00
-- url     : https://prove2.me/theorems/1791c10c-eae9-59e5-9de6-f4d32bc7dcd6
-- title:
--   Ramified Rank Eq Finrank
-- statement:
--   Definitions and structural lemmas for Ramified Rank Eq Finrank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedRankEqFinrank.lean

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_44.hex_5f.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_MulSingleMulApplySelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions
section Model
variable {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc}
open Classical in

structure FreeRankModel (A : ColumnsAtT R C) where
  H : Type
  [grp : Group H]
  [finH : Fintype H]
  X : Type
  [finX : Fintype X]
  [act : MulAction (A.vT → H) X]
  e : ∀ v, (A.Fv v)ˣ ≃* H
  E : A.Mu0 ≃ₗ[ℂ] (X → ℂ)
  free : ∀ (g : A.vT → H) (x : X), g • x = x → g = 1
  intertw : ∀ v (a : (A.Fv v)ˣ) (φ : A.Mu0) (h : A.rhoT v a (φ : C.cls 0 → C.Y 0 → ℂ) ∈ A.Mu0) (x : X),
    E ⟨A.rhoT v a φ, h⟩ x = E φ ((Pi.mulSingle v (e v a) : A.vT → H) • x)
attribute [instance] FreeRankModel.grp FreeRankModel.finH FreeRankModel.finX FreeRankModel.act
variable (A : ColumnsAtT R C)
theorem rho_mem_forms (v : A.vT) (a : (A.Fv v)ˣ) (φ : A.Mu0) : A.rhoT v a (φ : C.cls 0 → C.Y 0 → ℂ) ∈ A.Mu0 :=
  A.Mu0_stable v a (Submodule.mem_map_of_mem φ.2)
end Model
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
end


