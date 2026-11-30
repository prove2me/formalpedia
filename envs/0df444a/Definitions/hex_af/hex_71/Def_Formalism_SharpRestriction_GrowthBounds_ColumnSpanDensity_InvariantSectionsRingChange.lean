-- Prove2me | Definitions.hex_af.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsRingChange
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsRingChange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:49:57.748853+00:00
-- url     : https://prove2.me/theorems/af71c0d0-dfae-5f95-9f2d-34f31d13b60f
-- title:
--   Invariant Sections Ring Change
-- statement:
--   Definitions and structural lemmas for Invariant Sections Ring Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean

import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
section Lat
variable {O₁ K₁ O₂ K₂ : Type} [CommRing O₁] [Field K₁] [Algebra O₁ K₁] [CommRing O₂] [Field K₂] [Algebra O₂ K₂]
  (J : Iso2 O₁ K₁ O₂ K₂)
abbrev Iso2.pm {σ : Type*} : MvPolynomial σ K₁ →+* MvPolynomial σ K₂ := map (J.φF : K₁ →+* K₂)
end Lat
section RSl
variable {p n' : ℕ} {R₁ R₂ : RS p n'} (I : RSIso R₁ R₂)
def RSIso.JW : Iso2 R₁.W R₁.Qq R₂.W R₂.Qq := ⟨I.φW, I.φQ, I.hWQ⟩
def RSIso.JO : Iso2 R₁.O R₁.Kf R₂.O R₂.Kf := ⟨I.φO, I.φK, I.hOK⟩
def RSIso.JK : Iso2 R₁.Kf R₁.Kf R₂.Kf R₂.Kf := ⟨I.φK, I.φK, fun _ => rfl⟩
def RSIso.symm : RSIso R₂ R₁ where
  φW := I.φW.symm
  φQ := I.φQ.symm
  φO := I.φO.symm
  φK := I.φK.symm
  hWQ := I.JW.symm.h
  hOK := I.JO.symm.h
  hι x := by
    apply I.φK.injective
    rw [RingEquiv.apply_symm_apply, I.hι, RingEquiv.apply_symm_apply]
  hσ x := by
    apply I.φQ.injective
    rw [RingEquiv.apply_symm_apply, I.hσ, RingEquiv.apply_symm_apply]
  hj x := by
    apply I.φO.injective
    rw [RingEquiv.apply_symm_apply, I.hj, RingEquiv.apply_symm_apply]
  hw := by
    rw [← I.hw, RingEquiv.symm_apply_apply]
end RSl
end Formalism.MainNotions.flipOneThree.Pf
end


