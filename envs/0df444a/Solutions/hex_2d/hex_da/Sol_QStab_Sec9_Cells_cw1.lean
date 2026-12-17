-- Prove2me | solution 1 for QStab.Sec9.Cells.cw1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T01:26:50.926698+00:00
-- url     : https://prove2.me/submissions/9814278e-cfe4-4cf5-bee1-0997559ec67c

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_74.hex_cd.Thm_SymQStab_Nine_levelOneCapSixthCoeff

/-
# `Port.CW1`: child lemma CW1 of `coreWindowClosing`

**The one cheap child.**  The wedge's hypotheses already force the level-one window that its
own statement demands:

  `SymQStab.Nine.levelOneCapSixthCoeff` (Proved card `74cdb099`):
    `IsBoolean g -> (forall i, |fc g {i}| <= 1/6) -> W1 g <= 2/3`

The wedge assumes `2/3 < W1 g`.  Hence it is *not* the case that every level-one coefficient is
`<= 1/6`, so some level-one coefficient is strictly above `1/6`:

  `exists i, 1/6 < |fc g {i}|`.

This is a **contrapositive**, not a new mathematical fact: it uses only a Proved platform card and
the wedge's own hypothesis, so it introduces no risk and no new assumption.

**Content of this file is complete Lean** (no gap).
-/

set_option autoImplicit false

namespace Port

open SymQStab.Spec (IsBoolean)
open SymQStab.Structure (fc W1)


end Port

open SymQStab.Spec (IsBoolean)
open SymQStab.Structure (fc W1)

/-- **CW1.**  If `g` is Boolean and `W1 g > 2/3`, then some level-one Fourier coefficient of `g`
is strictly larger than `1/6` in absolute value.

Contrapositive of the Proved card `SymQStab.Nine.levelOneCapSixthCoeff`. -/

theorem solution :
∀ (N : ℕ) (g : (Fin N → Bool) → ℝ),
    SymQStab.Spec.IsBoolean g → 2 / 3 < SymQStab.Structure.W1 g →
    ∃ i : Fin N, 1 / 6 < |SymQStab.Structure.fc g {i}| := by
  intro N g hbool hW1
  by_contra h
  have hall : ∀ i : Fin N, |fc g {i}| ≤ 1 / 6 := by
    intro i
    by_contra hi
    exact h ⟨i, lt_of_not_ge hi⟩
  have hcap : W1 g ≤ 2 / 3 := SymQStab.Nine.levelOneCapSixthCoeff N g hbool hall
  linarith

/-- **CW1 in negation form.**  The wedge's own level-one window is stated with `<=` thresholds;
this is the exact form the core-window reduction needs: at least one level-one coefficient
escapes the `1/6` cap. -/
theorem CW1_not_le {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbool : IsBoolean g) (hW1 : 2 / 3 < W1 g) :
    ∃ i : Fin N, ¬ (|fc g {i}| ≤ 1 / 6) := by
  by_contra h
  have hall : ∀ i : Fin N, |fc g {i}| ≤ 1 / 6 := by
    intro i
    by_contra hi
    exact h ⟨i, hi⟩
  have hcap : W1 g ≤ 2 / 3 := SymQStab.Nine.levelOneCapSixthCoeff N g hbool hall
  linarith

/-- **CW1 at the wedge's own threshold.**  With `rho` in the wedge band the cap card gives the
strict escape from `1/6`; the wedge's *signed* hypothesis `1/6 + 2 (rho - 15/16) < fc g {i}` is a
stronger requirement that the wedge assumes, so CW1 is the part the core-window proof may use
freely. -/
theorem CW1_band {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbool : IsBoolean g) (hW1 : 2 / 3 < W1 g) :
    ∃ i : Fin N, 1 / 6 < |fc g {i}| :=
  solution N g hbool hW1