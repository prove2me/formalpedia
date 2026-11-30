-- Prove2me | Definitions.hex_ae.hex_78.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmKap
-- name    : Formalism_SharpRestriction_InertJacobiLevels_AsmKap
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T22:35:38.443689+00:00
-- url     : https://prove2.me/theorems/ae78b936-6659-5be8-9df6-d48b4eab5c72
-- title:
--   Asm Kap
-- statement:
--   Definitions and structural lemmas for Asm Kap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmKap.lean

import Definitions.hex_36.hex_ec.Def_Formalism_SharpRestriction_InertJacobiLevels_EtaSz
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
def gdOf (R : Ranks) : GC.GD := ⟨R, ⟨∅, ∅, 0, fun _ => PrimeClass.splitK⟩, fun _ => 0⟩
def glOf (R : Ranks) (sc : Scale) (Sc eta : ℝ) : GC.GParameters (gdOf R) := ⟨sc, Sc, eta⟩
def epOf (Ce : ℝ) (R : Ranks) (sc : Scale) : ℕ → ℕ :=
  fun p => ⌈Ce * (R.f : ℝ) * (R.k : ℝ) ^ 2 * Real.logb p sc.a⌉₊
def kapSetV (R : Ranks) (sc : Scale) (Sc : ℝ) (K : Consts) (p n' : ℕ) (TT : Finset (Fin n')) (a b : Fin n' → ℤ) :
    Set ℝ :=
  {κ | 0 ≤ κ ∧
    ∀ (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
      [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
      (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O),
      UnramifiedQuadraticSetting p n' W Qq O Kf ι σ j w →
      ∀ lam0 : Fin n' → Fin (R.k - 1 + 1) → ℤ, IsBaseWeight TT a b ⌊4 * Sc⌋₊ lam0 → IsDominant lam0 →
        LPprime (W := W) p n' ι σ w 1 lam0 ⌈GC.tIf K (glOf R sc Sc 0) p n' TT a b⌉₊ (GC.DIf K (glOf R sc Sc 0) p n') κ
          (8 * (GC.DIf K (glOf R sc Sc 0) p n' + 1))}
def kapIOf (R : Ranks) (sc : Scale) (Sc : ℝ) (K : Consts) : KapI :=
  fun p n' TT a b => sInf (kapSetV R sc Sc K p n' TT a b)
end Formalism.MainNotions.Inhab
end


