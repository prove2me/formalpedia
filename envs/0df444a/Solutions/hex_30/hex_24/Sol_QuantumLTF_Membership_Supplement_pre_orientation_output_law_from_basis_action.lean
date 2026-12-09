-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.pre_orientation_output_law_from_basis_action
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:32:37.641221+00:00
-- url     : https://prove2.me/submissions/8174e793-b396-40ab-8f19-ee9705959793

import Mathlib
import Theorems.hex_cc.hex_29.Thm_QuantumLTF_Membership_Supplement_retained_supported_transcript_marginal

set_option autoImplicit false
set_option linter.all false

open QuantumLTF.Membership.Supplement

theorem solution {S T D G X Q W : Type*} [Fintype S] [Fintype D] [Fintype G]
    [Nonempty S] [DecidableEq S] [DecidableEq T] [DecidableEq X]
    (embed : S × D ↪ G) (transcript : S ↪ T) (x : T → X)
    (c : S → ℂ) (inactive : D → ℂ) (prepared : Q → ℂ) (prob : T → ℝ)
    (normInactive : ∑ d, Complex.normSq (inactive d) = 1)
    (prob_in : ∀ s, prob (transcript s) = Complex.normSq (c s))
    (prob_out : ∀ t, t ∉ Set.range transcript → prob t = 0)
    (qout : W ≃ G × (X × Q)) (post : Equiv.Perm W) (input : S → D → Q → W)
    (before : W → ℂ)
    (before_inputs : ∀ s d q, before (input s d q) = c s * inactive d * prepared q)
    (before_zero : ∀ z, (∀ s d q, input s d q ≠ z) → before z = 0)
    (hpost : ∀ s d q, qout (post (input s d q)) = (embed (s,d),(x (transcript s),q))) :
    ∃ (label : G → T) (amp : G → ℂ),
      (∀ t, (∑ g, if label g = t then Complex.normSq (amp g) else 0) = prob t) ∧
      ∀ g v q, before (post.symm (qout.symm (g,(v,q)))) =
        if v = x (label g) then amp g * prepared q else 0 := by
  let out (g : G) (v : X) (q : Q) := before (post.symm (qout.symm (g,(v,q))))
  have on_neq (g : G) (v : X) (q : Q)
      (h : ∀ s d, (g,(v,q)) ≠ (embed (s,d),(x (transcript s),q))) :
      out g v q = 0 := by
    apply before_zero
    intro s d q' h'
    have h₁ : qout (post (input s d q')) = (g,(v,q)) := by
      rw [h',Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rw [hpost] at h₁
    have h₂ : q' = q := congrArg (fun z : G × (X × Q) => z.2.2) h₁
    subst q'
    exact h s d h₁.symm
  have onRange (s : S) (d : D) (v : X) (q : Q) :
      out (embed (s,d)) v q =
        if v = x (transcript s) then c s * inactive d * prepared q else 0 := by
    by_cases h : v = x (transcript s)
    · subst v
      rw [if_pos rfl]
      change before (post.symm (qout.symm (embed (s,d),(x (transcript s),q)))) = _
      rw [← hpost s d q,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact before_inputs s d q
    · rw [if_neg h]
      apply on_neq
      intro s' d' h'
      have E : (s,d) = (s',d') := embed.injective (congrArg Prod.fst h')
      have Hs : s = s' := congrArg Prod.fst E
      subst s'
      exact h (congrArg (fun z : G × (X × Q) => z.2.1) h')
  have offRange (g : G) (hg : g ∉ Set.range embed) (v : X) (q : Q) : out g v q = 0 := by
    apply on_neq
    intro s d h
    exact hg ⟨(s,d),(congrArg Prod.fst h).symm⟩
  exact retained_supported_transcript_marginal embed transcript x c inactive prepared prob
    normInactive prob_in prob_out out onRange offRange
