-- Prove2me | solution 1 for LangtonsAnt.wprobe_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:22.721062+00:00
-- url     : https://prove2.me/submissions/6fba0b05-a352-40cc-be0f-7393eafc5008

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
import Theorems.hex_d5.hex_13.Thm_LangtonsAnt_wcol_set
import Theorems.hex_7f.hex_89.Thm_LangtonsAnt_wfind_sound

open LangtonsAnt in
theorem solution {o : Cell} {g : ByteArray} {b : Bound} {c : CSt} (hok : WOk o g b c)
    (h : wprobe o g b c.pos c.dir = true) :
    ∃ (w : Drift) (D : Nat) (R : Cell → Prop), HighwayCert P w.vec R (run (P * D) (c.withBlack c.pos).abs) := by
  unfold wprobe at h
  cases hi : widx o c.pos with
  | none => rw [hi] at h; exact absurd h (by simp)
  | some i =>
    rw [hi] at h
    dsimp only at h
    by_cases hlt : i < g.size
    · rw [dif_pos hlt] at h
      obtain ⟨hcol, hbnd⟩ := hok (by omega)
      have hcol' : ∀ z, wcol o (g.set i 1 hlt) z = (c.black.insert c.pos).contains z := by
        intro z
        rw [wcol_set o g c.pos i hi hlt, Std.HashSet.contains_insert, hcol z]
        by_cases e : z = c.pos
        · rw [if_pos e, e]
          simp
        · rw [if_neg e]
          have e' : (c.pos == z) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]
            exact fun h' => e h'.symm
          rw [e', Bool.false_or]
      have e : wabs o (g.set i 1 hlt) c.pos c.dir = (c.withBlack c.pos).abs := by
        apply State.ext
        · funext z
          exact hcol' z
        · rfl
        · rfl
      have hb' : Bnd (b.incl c.pos 0) (wabs o (g.set i 1 hlt) c.pos c.dir) := by
        intro z hz d
        have hz' : wcol o (g.set i 1 hlt) z = true := hz
        rw [wcol_set o g c.pos i hi hlt] at hz'
        by_cases e' : z = c.pos
        · have h2 := b.lev_le_incl c.pos 0 d
          rw [e']
          omega
        · rw [if_neg e', hcol z] at hz'
          have h1 := hbnd z hz' d
          have h2 := b.le_incl c.pos 0 d
          omega
      rw [← e]
      exact wfind_sound o FUELS _ _ _ _ none 0 h hb'
    · rw [dif_neg hlt] at h
      exact absurd h (by simp)
