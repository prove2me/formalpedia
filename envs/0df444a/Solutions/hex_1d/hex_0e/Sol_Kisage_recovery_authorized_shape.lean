-- Prove2me | solution 1 for Kisage.recovery_authorized_shape
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:20:48.068378+00:00
-- url     : https://prove2.me/submissions/9d6c8382-4629-4316-99e4-f5af3bfeb797

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution (actor : ActorID) (owner : Option OwnerEntry)
    (obs : Observed) (anc : AncestorStatus) (granted : PermSet)
    (hAuth : (pureRecoverPath actor owner obs anc granted).authorized = true) :
    ∀ e', (pureRecoverPath actor owner obs anc granted).virtualOwner = some e' →
      e'.manager = actor ∧ e'.pending = none ∧
      (e'.origin = .created → ∃ e p v, owner = some e ∧ e.manager = actor ∧
        e.pending = some p ∧ p.previousEntry = some (.created, v)) := by
  unfold pureRecoverPath at hAuth ⊢
  cases owner with
  | none => contradiction
  | some e =>
    by_cases hm : e.manager = actor
    · simp only [hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hAuth ⊢
      cases hp : e.pending with
      | none => simp [hp] at hAuth
      | some p =>
        simp only [hp] at hAuth ⊢
        generalize hc : classifyPendingIntent actor p obs anc = result at hAuth ⊢
        obtain ⟨kind, next⟩ := result
        cases next with
        | none => contradiction
        | some next =>
          by_cases hg : PermSet.allows granted permOwn = true
          · simp only [hg, ↓reduceIte] at hAuth ⊢
            intro e' he
            cases next with
            | none => contradiction
            | some out =>
              simp only [Option.some.injEq] at he
              subst e'
              unfold classifyPendingIntent at hc
              split at hc
              · simp at hc
              · split at hc
                · simp at hc
                · cases ho : p.op <;> cases hv : p.previousEntry <;> cases ht : p.target <;>
                    cases hob : obs <;> simp [ho, hv, ht, hob] at hc
                  all_goals repeat first | split at hc | (simp_all)
                  all_goals repeat (first | split at hc | simp_all)
                  all_goals obtain ⟨_, rfl⟩ := hc
                  all_goals simp_all
                  all_goals intro hOrig
                  all_goals exact ⟨_, Prod.ext hOrig rfl⟩
          · simp [hg] at hAuth
    · simp [hm] at hAuth
end Kisage
