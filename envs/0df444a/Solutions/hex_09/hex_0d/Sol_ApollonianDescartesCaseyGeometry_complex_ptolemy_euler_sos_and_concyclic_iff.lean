-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.complex_ptolemy_euler_sos_and_concyclic_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:15:51.712638+00:00
-- url     : https://prove2.me/submissions/2977ac38-0f66-4dde-bd42-457c5b7a791f

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD
import Theorems.hex_a2.hex_db.Thm_ApollonianDescartesCaseyGeometry_sq_eq_zero_int
import Theorems.hex_12.hex_45.Thm_ApollonianDescartesCaseyGeometry_sq_nonneg_int

open ApollonianDescartesCaseyGeometry

theorem solution (z1 z2 z3 z4 : Int × Int) :
    let u := cmul (csub z1 z2) (csub z3 z4);
    let v := cmul (csub z1 z4) (csub z2 z3);
    let w := cmul (csub z1 z3) (csub z2 z4);
    let uv := cmul u (cconj v);
    cadd u v = w ∧
    cnorm2 u * cnorm2 v - uv.1 ^ 2 = uv.2 ^ 2 ∧
    uv.1 ^ 2 ≤ cnorm2 u * cnorm2 v ∧
    cnorm2 w - cnorm2 u - cnorm2 v = 2 * uv.1 ∧
    ((cnorm2 w - cnorm2 u - cnorm2 v) ^ 2 = 4 * cnorm2 u * cnorm2 v ↔ uv.2 = 0) := by
  dsimp only
  have hpe : cadd (cmul (csub z1 z2) (csub z3 z4)) (cmul (csub z1 z4) (csub z2 z3))
      = cmul (csub z1 z3) (csub z2 z4) := by
    rcases z1 with ⟨x1, y1⟩; rcases z2 with ⟨x2, y2⟩; rcases z3 with ⟨x3, y3⟩; rcases z4 with ⟨x4, y4⟩
    dsimp only [cadd, csub, cmul]
    exact Prod.ext (by grind) (by grind)
  have hgen : ∀ (u v : Int × Int),
      cnorm2 u * cnorm2 v - (cmul u (cconj v)).1 ^ 2 = (cmul u (cconj v)).2 ^ 2 ∧
      (cmul u (cconj v)).1 ^ 2 ≤ cnorm2 u * cnorm2 v ∧
      cnorm2 (cadd u v) - cnorm2 u - cnorm2 v = 2 * (cmul u (cconj v)).1 ∧
      ((cnorm2 (cadd u v) - cnorm2 u - cnorm2 v) ^ 2 = 4 * cnorm2 u * cnorm2 v ↔ (cmul u (cconj v)).2 = 0) := by
    rintro ⟨ur, ui⟩ ⟨vr, vi⟩
    dsimp only [cadd, cmul, cconj, cnorm2]
    have hlag : (ur ^ 2 + ui ^ 2) * (vr ^ 2 + vi ^ 2) - (ur * vr - ui * -vi) ^ 2 = (ur * -vi + ui * vr) ^ 2 := by grind
    have hsq_nn := sq_nonneg_int (ur * -vi + ui * vr)
    have hdiff : ((ur + vr) ^ 2 + (ui + vi) ^ 2) - (ur ^ 2 + ui ^ 2) - (vr ^ 2 + vi ^ 2) = 2 * (ur * vr - ui * -vi) := by grind
    have h4 : (2 * (ur * vr - ui * -vi)) ^ 2 - 4 * (ur ^ 2 + ui ^ 2) * (vr ^ 2 + vi ^ 2)
        = -4 * (ur * -vi + ui * vr) ^ 2 := by grind
    refine ⟨hlag, by omega, hdiff, ?_⟩
    rw [hdiff]
    constructor
    · intro heq; exact sq_eq_zero_int (by omega)
    · intro hz; rw [hz] at h4; grind
  have hg := hgen (cmul (csub z1 z2) (csub z3 z4)) (cmul (csub z1 z4) (csub z2 z3))
  rw [hpe] at hg
  exact ⟨hpe, hg⟩
