-- Prove2me | Definitions.hex_ea.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MemLeviGLOf
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MemLeviGLOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T18:31:43.065289+00:00
-- url     : https://prove2.me/theorems/ea73383c-34d5-516e-aead-b565e47e42d6
-- title:
--   Mem Levi GLOf
-- statement:
--   Definitions and structural lemmas for Mem Levi GLOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/MemLeviGLOf.lean

import Definitions.hex_2e.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ParabolicFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.IwaMeasEx.PD
open Matrix Formalism.L2.S.S7.WittLeviSubgroups
section Gen
variable {R : Type} [CommRing R] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin n)
def RelM (g Fm : Matrix (Fin n) (Fin n) R) (T : Matrix ι ι R) : Prop :=
  g * Fm = Fm * T.submatrix e.symm e.symm
def cols (Fm : Matrix (Fin n) (Fin n) R) (r : ι) : Fin n → R := fun i => Fm i (e r)
variable {e}
variable (lev : ι → ℕ)
def BLo (T : Matrix ι ι R) : Prop := ∀ s r, lev r < lev s → T s r = 0
def BHi (T : Matrix ι ι R) : Prop := ∀ s r, lev s < lev r → T s r = 0
def BUn (T : Matrix ι ι R) : Prop := BLo lev T ∧ ∀ s r, lev s = lev r → T s r = if s = r then 1 else 0
def bd (T : Matrix ι ι R) : Matrix ι ι R := fun s r => if lev s = lev r then T s r else 0
end Gen
section Form
variable {R : Type} [CommRing R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (lev : ι → ℕ) (a : ℕ)
def AntiLev (W : Matrix ι ι R) : Prop := ∀ q r, W q r ≠ 0 → lev q + lev r = 2 * a
def RowProp (W : Matrix ι ι R) : Prop :=
  ∀ s, a < lev s → ∃ t, lev t + lev s = 2 * a ∧ lev t < a ∧ ∀ q, W t q = if q = s then 1 else 0
def PBT (T : Matrix ι ι R) : Prop := ∀ s r, lev r < a → lev r < lev s → T s r = 0
end Form
end PI.IwaMeasEx.PD
end


