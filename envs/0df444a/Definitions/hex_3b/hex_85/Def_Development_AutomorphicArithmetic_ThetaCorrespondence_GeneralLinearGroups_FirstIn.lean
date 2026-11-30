-- Prove2me | Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:26:47.537841+00:00
-- url     : https://prove2.me/theorems/3b8592c9-27d7-52e4-93dc-d38e34cd8e24
-- title:
--   First In
-- statement:
--   Definitions and structural lemmas for First In, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/FirstIn.lean

import Mathlib
import Definitions.hex_44.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_CasselmanSuffTemp
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas
namespace UpperTheory.Lit.Red
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def FirstIn (x : IrrGL k) (P : Set (IrrGL k)) : Prop :=
  ∀ (q : Fin 2 → IrrGL k) (hq : ∑ a, (q a).1 = x.1), (q 0).IsCusp → jm q hq x.rep ≠ 0 → q 0 ∈ P
def LastIn (x : IrrGL k) (P : Set (IrrGL k)) : Prop :=
  ∀ (q : Fin 2 → IrrGL k) (hq : ∑ a, (q a).1 = x.1), (q 1).IsCusp → jm q hq x.rep ≠ 0 → q 1 ∈ P
def SuppIn (x : IrrGL k) (P : Set (IrrGL k)) : Prop :=
  ∃ A : Multiset (IrrGL k), HasSupport x.rep A ∧ ∀ y ∈ A, y ∈ P
def Emb (x y z : IrrGL k) : Prop :=
  ∃ (hd : ∑ a, (![y, z] a).1 = x.1) (f : x.rep.IntertwiningMap (prodIrr ![y, z] hd)), Function.Injective f
def Occ (x y z : IrrGL k) : Prop :=
  ∃ hd : ∑ a, (![y, z] a).1 = x.1, jhMult x.rep (prodIrr ![y, z] hd) ≠ 0
def up (ρ : IrrGL k) : Set (IrrGL k) := {y | ∃ n : ℕ, y = ρ.nu (n : ℂ)}
end UpperTheory.Lit.Red
end


