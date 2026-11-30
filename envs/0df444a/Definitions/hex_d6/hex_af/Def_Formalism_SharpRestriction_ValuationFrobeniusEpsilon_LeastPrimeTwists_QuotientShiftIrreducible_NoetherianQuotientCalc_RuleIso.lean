-- Prove2me | Definitions.hex_d6.hex_af.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleIso
-- name    : Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleIso
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:46:59.077328+00:00
-- url     : https://prove2.me/theorems/d6af0292-dabd-5b6c-a083-b57c97e03348
-- title:
--   Rule Iso
-- statement:
--   Definitions and structural lemmas for Rule Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleIso.lean

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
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
namespace GIso
variable {F G : GMod B R k}
theorem mem_gr_iff (φ : GIso F G) (m : Deg k) (x : F.M) : φ.e x ∈ G.gr m ↔ x ∈ F.gr m := by
  rw [← φ.map_gr m]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have : y = x := φ.e.injective hxy
    exact this ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩
def grEquiv (φ : GIso F G) (m : Deg k) : F.gr m ≃ₗ[B] G.gr m :=
  LinearEquiv.ofSubmodules (φ.e.restrictScalars B) (F.gr m) (G.gr m) (by
    rw [← φ.map_gr m]; rfl)
def sub (φ : GIso F G) (N : Submodule R F.M) (N' : Submodule R G.M)
    (h : N.map (φ.e : F.M →ₗ[R] G.M) = N') : GIso (F.sub N) (G.sub N') where
  e := LinearEquiv.ofSubmodules φ.e N N' h
  map_gr m := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (φ.mem_gr_iff m x.1).2 hx
    · intro hy
      refine ⟨(LinearEquiv.ofSubmodules φ.e N N' h).symm y, ?_, ?_⟩
      · have h1 : φ.e ((LinearEquiv.ofSubmodules φ.e N N' h).symm y).1 = y.1 := by
          have := congrArg Subtype.val
            ((LinearEquiv.ofSubmodules φ.e N N' h).apply_symm_apply y)
          exact this
        have h2 : φ.e ((LinearEquiv.ofSubmodules φ.e N N' h).symm y).1 ∈ G.gr m := by
          rw [h1]; exact hy
        exact (φ.mem_gr_iff m _).1 h2
      · exact (LinearEquiv.ofSubmodules φ.e N N' h).apply_symm_apply y
def quo (φ : GIso F G) (N : Submodule R F.M) (N' : Submodule R G.M)
    (h : N.map (φ.e : F.M →ₗ[R] G.M) = N') : GIso (F.quo N) (G.quo N') where
  e := Submodule.Quotient.equiv N N' φ.e h
  map_gr m := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨φ.e x, (φ.mem_gr_iff m x).2 hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨N.mkQ (φ.e.symm z), ⟨φ.e.symm z, ?_, rfl⟩, ?_⟩
      · apply (φ.mem_gr_iff m _).1
        rw [LinearEquiv.apply_symm_apply]; exact hz
      · show N'.mkQ (φ.e (φ.e.symm z)) = N'.mkQ z
        rw [LinearEquiv.apply_symm_apply]
def shift (φ : GIso F G) (d : Deg k) : GIso (F.shift d) (G.shift d) where
  e := φ.e
  map_gr m := φ.map_gr (m - d)
def quot (φ : GIso F G) (s : R) : GIso (F.quot s) (G.quot s) :=
  φ.quo _ _ (by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨φ.e x, (φ.e.map_smul s x).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨s • φ.e.symm z, ⟨φ.e.symm z, rfl⟩, ?_⟩
      show φ.e (s • φ.e.symm z) = s • z
      rw [map_smul, LinearEquiv.apply_symm_apply])
def ann (φ : GIso F G) (s : R) (d : Deg k) : GIso (F.ann s d) (G.ann s d) :=
  (φ.sub _ _ (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : s • x = 0 := hx
      show s • φ.e x = 0
      rw [← map_smul, hx', map_zero]
    · intro hy
      have hy' : s • y = 0 := hy
      refine ⟨φ.e.symm y, ?_, φ.e.apply_symm_apply y⟩
      show s • φ.e.symm y = 0
      rw [← map_smul, hy', map_zero])).shift d
end GIso
end Formalism.MainNotions.V.Pf.V2.Calc


