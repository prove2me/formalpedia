-- Prove2me | solution 1 for PvsNP.batched_prefix_handoff
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T05:23:53.603128+00:00
-- url     : https://prove2.me/submissions/12d33421-98e5-4dc5-ad18-73909ae8569e

import Mathlib.Data.List.Infix

set_option autoImplicit false

/-- A witness packet remains correct under an arbitrary sequence of
contiguous blocks. A retired packet certifies that no witness fits. -/
theorem solution {Code Symbol : Type}
    (word : Code → List Symbol)
    (choose : ℕ → Code → List Symbol → Option Code)
    (valid : ∀ cut old block,
      match choose cut old block with
      | none => ¬ ∃ c, (word old).take cut ++ block <+: word c
      | some c => (word old).take cut ++ block <+: word c)
    (seen : List Symbol) (packet : Option Code)
    (initial : match packet with
      | none => ¬ ∃ c, seen <+: word c
      | some c => seen <+: word c)
    (blocks : List (List Symbol)) :
    let terminal := blocks.foldl
      (fun (state : ℕ × Option Code) block =>
        (state.1 + block.length, state.2.bind (fun old => choose state.1 old block)))
      (seen.length, packet)
    terminal.1 = (seen ++ blocks.flatten).length ∧
      match terminal.2 with
      | none => ¬ ∃ c, seen ++ blocks.flatten <+: word c
      | some c => seen ++ blocks.flatten <+: word c := by
  induction blocks generalizing seen packet with
  | nil => simpa using initial
  | cons first rest ih =>
    let next := packet.bind (fun old => choose seen.length old first)
    have extended :
        match next with
        | none => ¬ ∃ c, seen ++ first <+: word c
        | some c => seen ++ first <+: word c := by
      cases packet with
      | none =>
        change ¬ ∃ c, seen ++ first <+: word c
        rintro ⟨c, fit⟩
        exact initial ⟨c, (show seen <+: seen ++ first from ⟨first, rfl⟩).trans fit⟩
      | some old =>
        have prefixValue : (word old).take seen.length = seen :=
          (List.prefix_iff_eq_take.mp initial).symm
        have localFit := valid seen.length old first
        rw [prefixValue] at localFit
        exact localFit
    simpa only [List.foldl_cons, List.flatten_cons, List.length_append,
      List.append_assoc, next] using ih (seen ++ first) next extended
