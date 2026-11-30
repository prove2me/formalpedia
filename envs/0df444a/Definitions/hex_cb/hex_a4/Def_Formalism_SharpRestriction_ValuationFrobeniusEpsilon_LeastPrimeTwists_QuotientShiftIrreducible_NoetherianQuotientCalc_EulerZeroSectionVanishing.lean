-- Prove2me | Definitions.hex_cb.hex_a4.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerZeroSectionVanishing
-- name    : Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerZeroSectionVanishing
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:00:23.13186+00:00
-- url     : https://prove2.me/theorems/cba41302-c490-58e4-bdde-12700cca5e5a
-- title:
--   Euler Zero Section Vanishing
-- statement:
--   Definitions and structural lemmas for Euler Zero Section Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerZeroSectionVanishing.lean

import Definitions.hex_d6.hex_af.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleIso
import Definitions.hex_1a.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.V.Pf.V2.Calc
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
def GIso.quoBot (F : GMod B R k) (N : Submodule R F.M) (h : N = ⊥) : GIso (F.quo N) F where
  e := Submodule.quotEquivOfEqBot N h
  map_gr m := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hx
    · intro hy
      exact ⟨N.mkQ y, ⟨y, hy, rfl⟩, rfl⟩
def GIso.subTop (F : GMod B R k) (N : Submodule R F.M) (h : N = ⊤) : GIso (F.sub N) F where
  e := LinearEquiv.ofTop N h
  map_gr m := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y, h ▸ Submodule.mem_top⟩, hy, rfl⟩
def GIso.quotOfZero (F : GMod B R k) (s : R) (h : ∀ x : F.M, s • x = 0) : GIso (F.quot s) F :=
  GIso.quoBot F _ (by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    exact h x)
def GIso.annOfZero (F : GMod B R k) (s : R) (d : Deg k) (h : ∀ x : F.M, s • x = 0) :
    GIso (F.ann s d) (F.shift d) :=
  (GIso.subTop F _ (by
    rw [eq_top_iff]
    intro x _
    exact h x)).shift d
end Formalism.MainNotions.V.Pf.V2.Calc


