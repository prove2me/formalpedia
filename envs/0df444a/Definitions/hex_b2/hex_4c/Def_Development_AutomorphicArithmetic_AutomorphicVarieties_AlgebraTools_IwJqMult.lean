-- Prove2me | Definitions.hex_b2.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqMult
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqMult
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:41:08.2697+00:00
-- url     : https://prove2.me/theorems/b24c62ca-029e-5edb-bff6-1bd2224865ee
-- title:
--   Iw Jq Mult
-- statement:
--   Definitions and structural lemmas for Iw Jq Mult, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwJqMult.lean

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_ff.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools GlobalTheory.PRep
namespace UpperTheory.V.AlgebraTools.JqMult
section Lin
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def Tri (ρ : Representation ℂ G V) {N : ℕ} (χ : Fin N → G →* ℂˣ) : Prop :=
  ∃ S : Fin (N + 1) → Submodule ℂ V, Monotone S ∧ S 0 = ⊥ ∧ S (Fin.last N) = ⊤ ∧ ∀ t : Fin N,
    (∀ x ∈ S t.succ, ∀ y ∈ S t.succ, y ∈ S t.castSucc ∨ ∃ a : ℂ, x - a • y ∈ S t.castSucc) ∧
      ∀ g, ∀ x ∈ S t.succ, ρ g x - (χ t g : ℂ) • x ∈ S t.castSucc
end Lin
section Cell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Cell
end UpperTheory.V.AlgebraTools.JqMult


