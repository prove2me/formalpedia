-- Prove2me | Definitions.hex_08.hex_da.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_GIface
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_GIface
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:01:30.764424+00:00
-- url     : https://prove2.me/theorems/08da65d3-0c0a-56c2-b595-0b99bf81b610
-- title:
--   GIface
-- statement:
--   Definitions and structural lemmas for GIface, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/GIface.lean

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
namespace UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def HasDetVec {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin N) k) V)
    (η : kˣ →* ℂˣ) : Prop :=
  ∃ v : V, v ≠ 0 ∧ ∀ g ∈ KO k (Fin N), ρ g v = (η (GeneralLinearGroup.det g) : ℂ) • v
def IsTwSphProd {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V)
    {s : ℕ} (d : Fin s → ℕ) (hd : ∑ a, d a = n) (η : Fin s → kˣ →* ℂˣ) : Prop :=
  ∃ (X : Fin s → Type) (_ : ∀ a, AddCommGroup (X a)) (_ : ∀ a, Module ℂ (X a))
    (σ : ∀ a, Representation ℂ (GL (Fin (d a)) k) (X a)),
    (∀ a, IsSmooth (σ a)) ∧ (∀ a, (σ a).IsIrreducible) ∧ (∀ a, HasDetVec (σ a) (η a)) ∧
      Nonempty (π.Equiv (multiProd (stdBlocks d hd) σ))
end UpperTheory.TNZ


