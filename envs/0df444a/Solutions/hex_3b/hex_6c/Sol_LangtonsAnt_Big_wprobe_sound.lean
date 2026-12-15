-- Prove2me | solution 1 for LangtonsAnt.Big.wprobe_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:23.908397+00:00
-- url     : https://prove2.me/submissions/8adafeec-b2cf-4db5-b3aa-a7bf7df9aa7a

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
import Theorems.hex_21.hex_f6.Thm_LangtonsAnt_Big_wcol_set
import Theorems.hex_61.hex_d6.Thm_LangtonsAnt_Big_wfind_sound

open LangtonsAnt in
theorem solution {o : Cell} {g : ByteArray} {b : Bound} {c : CSt} (hok : Big.WOk o g b c)
    (h : Big.wprobe o g b c.pos c.dir = true) :
    ∃ (w : Drift) (D : Nat) (R : Cell → Prop), HighwayCert P w.vec R (run (P * D) (c.withBlack c.pos).abs) := by
  unfold Big.wprobe at h
  cases hi : Big.widx o c.pos with
  | none => rw [hi] at h; exact absurd h (by simp)
  | some i =>
    rw [hi] at h
    dsimp only at h
    by_cases hlt : i < g.size
    · rw [dif_pos hlt] at h
      obtain ⟨hcol, hbnd⟩ := hok (by omega)
      have hcol' : ∀ z, Big.wcol o (g.set i 1 hlt) z = (c.black.insert c.pos).contains z := by
        intro z
        rw [Big.wcol_set o g c.pos i hi hlt, Std.HashSet.contains_insert, hcol z]
        by_cases e : z = c.pos
        · rw [if_pos e, e]
          simp
        · rw [if_neg e]
          have e' : (c.pos == z) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]
            exact fun h' => e h'.symm
          rw [e', Bool.false_or]
      have e : Big.wabs o (g.set i 1 hlt) c.pos c.dir = (c.withBlack c.pos).abs := by
        apply State.ext
        · funext z
          exact hcol' z
        · rfl
        · rfl
      have hb' : Bnd (b.incl c.pos 0) (Big.wabs o (g.set i 1 hlt) c.pos c.dir) := by
        intro z hz d
        have hz' : Big.wcol o (g.set i 1 hlt) z = true := hz
        rw [Big.wcol_set o g c.pos i hi hlt] at hz'
        by_cases e' : z = c.pos
        · have h2 := b.lev_le_incl c.pos 0 d
          rw [e']
          omega
        · rw [if_neg e', hcol z] at hz'
          have h1 := hbnd z hz' d
          have h2 := b.le_incl c.pos 0 d
          omega
      rw [← e]
      exact Big.wfind_sound o FUELS _ _ _ _ none 0 h hb'
    · rw [dif_neg hlt] at h
      exact absurd h (by simp)
