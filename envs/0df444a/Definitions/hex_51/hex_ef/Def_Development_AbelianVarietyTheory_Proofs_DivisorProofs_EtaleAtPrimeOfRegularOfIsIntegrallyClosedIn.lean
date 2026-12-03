-- Prove2me | Definitions.hex_51.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAtPrimeOfRegularOfIsIntegrallyClosedIn
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAtPrimeOfRegularOfIsIntegrallyClosedIn
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T04:42:27.774068+00:00
-- url     : https://prove2.me/theorems/51ef9c02-efd6-5242-b08e-2de01031190f
-- title:
--   Etale At Prime Of Regular Of Is Integrally Closed In
-- statement:
--   Definitions and structural lemmas for Etale At Prime Of Regular Of Is Integrally Closed In, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAtPrimeOfRegularOfIsIntegrallyClosedIn.lean

import Mathlib
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosureOfIsArtinianRing
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationIntegralClosureEquiv
import Theorems.hex_37.hex_f7.Thm_GlobalTheory_RootAdjoin_isIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
namespace GlobalTheory.PurityLoc
noncomputable def integralClosureEquiv (R C : Type) [CommRing R] [CommRing C] [Algebra R C]
    [Algebra.IsIntegral R C] (M : Submonoid R)
    (h : IsIntegrallyClosedIn C (Localization (Algebra.algebraMapSubmonoid C M))) :
    C ≃ₐ[R] integralClosure R (Localization (Algebra.algebraMapSubmonoid C M)) :=
  AlgEquiv.ofBijective
    ((IsScalarTower.toAlgHom R C _).codRestrict _ fun c =>
      (Algebra.IsIntegral.isIntegral (R := R) c).map (IsScalarTower.toAlgHom R C _))
    (by
      obtain ⟨hinj, hcl⟩ := isIntegrallyClosedIn_iff.mp h
      refine ⟨fun x y hxy => hinj (congrArg Subtype.val hxy), fun ⟨x, hx⟩ => ?_⟩
      obtain ⟨c, hc⟩ := hcl (hx.tower_top (A := C))
      exact ⟨c, Subtype.ext hc⟩)
end GlobalTheory.PurityLoc


