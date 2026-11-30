-- Prove2me | Definitions.hex_52.hex_6f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SingularModuliClassField_bf08821eb4b31b7c
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SingularModuliClassField_bf08821eb4b31b7c
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:36:52.654823+00:00
-- url     : https://prove2.me/theorems/526fbaeb-0e46-5e72-a4d1-0486565a6fe4
-- title:
--   Singular Moduli Class Field
-- statement:
--   Definitions and structural lemmas for Singular Moduli Class Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SingularModuliClassField.lean

import Mathlib
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Published
def SingularModuliClassField : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Algebra K ℂ],
    Module.finrank ℚ K = 2 →
    ∀ (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (L : PeriodPair), IsIdealLattice 𝔞 L →
      IsHilbertClassField K⟮(latticeCurve L).j⟯ ∧
      Module.finrank K K⟮(latticeCurve L).j⟯ = classNumber K ∧
      (minpoly K (latticeCurve L).j).rootSet ℂ = idealInvariants K
end GlobalTheory.Published


