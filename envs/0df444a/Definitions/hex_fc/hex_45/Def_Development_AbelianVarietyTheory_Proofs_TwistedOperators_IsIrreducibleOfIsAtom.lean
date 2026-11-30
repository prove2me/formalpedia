-- Prove2me | Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleOfIsAtom
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleOfIsAtom
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:52:26.66427+00:00
-- url     : https://prove2.me/theorems/fc45bbd2-daed-5264-be19-a64d231294dd
-- title:
--   Is Irreducible Of Is Atom
-- statement:
--   Definitions and structural lemmas for Is Irreducible Of Is Atom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsIrreducibleOfIsAtom.lean

import Mathlib
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses GlobalTheory.TypeDim ValuativeRel
open scoped TensorProduct
namespace GlobalTheory.MaschkeForms
open Representation
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
def orbitSpan (π : Representation ℂ G V) (x : V) : Subrepresentation π where
  toSubmodule := Submodule.span ℂ (Set.range fun h : G => π h x)
  apply_mem_toSubmodule g v hv := by
    have : Submodule.span ℂ (Set.range fun h : G => π h x) ≤
        (Submodule.span ℂ (Set.range fun h : G => π h x)).comap (π g) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨g * h, by show π (g * h) x = π g (π h x); rw [map_mul]; rfl⟩
    exact this hv
theorem isCompl_toSubmodule {π : Representation ℂ G V} {S T : Subrepresentation π} (h : IsCompl S T) :
    IsCompl S.toSubmodule T.toSubmodule := by
  constructor
  · rw [disjoint_iff]; exact congrArg Subrepresentation.toSubmodule h.inf_eq_bot
  · rw [codisjoint_iff]; exact congrArg Subrepresentation.toSubmodule h.sup_eq_top
theorem proj_left {π : Representation ℂ G V} {S T : Subrepresentation π} (h : IsCompl S T) (v : V)
    (hv : v ∈ S.toSubmodule) :
    S.toSubmodule.projectionOnto T.toSubmodule (isCompl_toSubmodule h) v = ⟨v, hv⟩ :=
  Submodule.projectionOnto_apply_left (isCompl_toSubmodule h) ⟨v, hv⟩
theorem proj_right {π : Representation ℂ G V} {S T : Subrepresentation π} (h : IsCompl S T) (v : V)
    (hv : v ∈ T.toSubmodule) :
    S.toSubmodule.projectionOnto T.toSubmodule (isCompl_toSubmodule h) v = 0 :=
  Submodule.projectionOnto_apply_right (isCompl_toSubmodule h) ⟨v, hv⟩
def proj {π : Representation ℂ G V} {S T : Subrepresentation π} (h : IsCompl S T) :
    π.IntertwiningMap S.toRepresentation :=
  (S.toSubmodule.projectionOnto T.toSubmodule (isCompl_toSubmodule h)).intertwiningMap_of_isIntertwiningMap
    π S.toRepresentation (by
      intro g v
      have hv : v ∈ S.toSubmodule ⊔ T.toSubmodule := by
        rw [(isCompl_toSubmodule h).sup_eq_top]; exact Submodule.mem_top
      obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add, map_add, map_add, proj_left h _ (S.apply_mem_toSubmodule g hs),
        proj_right h _ (T.apply_mem_toSubmodule g ht), proj_left h s hs, proj_right h t ht, add_zero, add_zero]
      rfl)
end GlobalTheory.MaschkeForms


