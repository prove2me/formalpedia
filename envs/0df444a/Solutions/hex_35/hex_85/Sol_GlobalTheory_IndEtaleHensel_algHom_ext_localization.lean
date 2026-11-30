-- Prove2me | solution 1 for GlobalTheory.IndEtaleHensel.algHom_ext_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:29.984259+00:00
-- url     : https://prove2.me/submissions/56047490-0040-497d-b1a8-84f1469b7646

import Mathlib
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselianStatement
import Definitions.hex_95.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomExtLocalization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.IndEtaleHensel
namespace GlobalTheory.IndEtaleHensel
theorem _root_.solution {R A P : Type} [CommRing R] [CommRing A] [CommRing P]
    [Algebra R A] [Algebra R P] (q : Ideal A) [q.IsPrime]
    (φ₁ φ₂ : Localization.AtPrime q →ₐ[R] P)
    (h : φ₁.comp (IsScalarTower.toAlgHom R A (Localization.AtPrime q)) =
      φ₂.comp (IsScalarTower.toAlgHom R A (Localization.AtPrime q))) : φ₁ = φ₂ := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext q.primeCompl
  exact RingHom.ext fun a => DFunLike.congr_fun h a
end GlobalTheory.IndEtaleHensel
