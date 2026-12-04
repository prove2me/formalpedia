-- Prove2me | Definitions.hex_76.hex_09.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_InvarianceUnderIsomorphism
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_InvarianceUnderIsomorphism
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T14:56:41.564871+00:00
-- url     : https://prove2.me/theorems/7609a89d-dd2e-5b15-bc32-4e8c22cd7b20
-- title:
--   Invariance Under Isomorphism
-- statement:
--   Definitions and structural lemmas for Invariance Under Isomorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/InvarianceUnderIsomorphism.lean

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_4c.hex_d1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IsoInvariance
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
theorem isIso_resLE_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  infer_instance
def preimageOpensIso {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    Scheme.Opens.toScheme ((Opens.map e.hom.base).obj U) ≅ Scheme.Opens.toScheme U :=
  letI := isIso_resLE_of_iso e U
  asIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl)
def OrderCertificateIsoInvariantOfMaxContact : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
      (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (_hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (_hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        IsSmoothDivisor ((U z hz).ι ≫ p) (H z hz))
      (_hNsubH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (_hZH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
      (_hJnone : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = Option.none →
        IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
          ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)))
      (_hJcomp : ∀ (z : ↥W) (hz : z ∈ Z.support) (Jz : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some Jz → NonzeroOnComponents Jz)
      (_hJloc : ∀ (z : ↥W) (hz : z ∈ Z.support) (Jz : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some Jz →
          ∀ x : ↥(H z hz).subscheme,
            ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
              ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
                Jz.comap V.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V.ι)
      (_hJcert : ∀ (z : ↥W) (hz : z ∈ Z.support) (Jz : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some Jz →
          PrincipalizationCertificate (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) Jz μ
            (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
            ((Z.comap (U z hz).ι).comap (H z hz).subschemeι))
      (_hJtrans : ∀ (z : ↥W) (hz : z ∈ Z.support) (Jz : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some Jz →
          ∀ (X : Scheme.{u}) (f : X ≅ (H z hz).subscheme),
            PrincipalizationCertificate X (f.hom ≫ (H z hz).subschemeι ≫ (U z hz).ι ≫ p) (Jz.comap f.hom) μ
              (⇑f.hom.base ⁻¹' (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem))
              (((Z.comap (U z hz).ι).comap (H z hz).subschemeι).comap f.hom))
      (W' : Scheme.{u}) (e : W' ≅ W),
    OrderCertificate W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom)
end FunctorialResolution.EmbeddedResolution
end


