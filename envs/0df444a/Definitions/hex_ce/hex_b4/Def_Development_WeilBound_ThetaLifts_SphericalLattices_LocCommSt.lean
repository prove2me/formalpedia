-- Prove2me | Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T13:39:13.491035+00:00
-- url     : https://prove2.me/theorems/ceb4de64-fdc2-5bdf-8b31-6d29a88809ac
-- title:
--   Loc Comm St
-- statement:
--   Definitions and structural lemmas for Loc Comm St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/LocCommSt.lean

import Definitions.hex_1e.hex_70.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocModSt
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Sph.M2
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
def LocCommSt : Prop :=
  ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (c : L →+* L) (q : ℕ), IsUnramInv ϖ c q →
    ∀ (m : ℕ), ∀ p ∈ PW L c m,
      ((KPW L c m).map (MulAut.conj p).toMonoidHom).relIndex (KPW L c m) ≠ 0 ∧
        (KPW L c m).relIndex ((KPW L c m).map (MulAut.conj p).toMonoidHom) ≠ 0
def ZCountSt : Prop :=
  ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (c : L →+* L) (q : ℕ), IsUnramInv ϖ c q →
    ∀ (m : ℕ) (x : Lˣ), (x : L) = ϖ →
      (KPW L c m).map (MulAut.conj (zW L m x)).toMonoidHom ≤ KPW L c m ∧
        ((KPW L c m).map (MulAut.conj (zW L m x)).toMonoidHom).relIndex (KPW L c m) = q ^ (2 * m * m)
def GenSt : Prop :=
  ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (c : L →+* L) (q : ℕ), IsUnramInv ϖ c q →
    ∀ (m : ℕ) (χ : GL (Fin m ⊕ Fin m) L → ℝ), (∀ a ∈ PW L c m, ∀ b ∈ PW L c m, χ (a * b) = χ a * χ b) →
      (∀ a ∈ PW L c m, 0 < χ a) → (∀ k ∈ KPW L c m, χ k = 1) → (∀ x : Lˣ, (x : L) = ϖ → χ (zW L m x) = 1) →
      ∀ a ∈ PW L c m, χ a = 1
end PositivityTheory.Sph.M2
end


