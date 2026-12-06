-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.PrincipalizationCertificate.comap_iso_of_eq_iso_hom_comp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:57:07.30642+00:00
-- url     : https://prove2.me/submissions/0d21221b-efcf-4b6a-964a-81927736931b

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_76.hex_09.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_InvarianceUnderIsomorphism
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_4c.hex_d1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IsoInvariance
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_29.hex_13.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ComapSubschemeIso
import Theorems.hex_08.hex_6d.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationCertificate_comap_iso_of_eq
import Theorems.hex_41.hex_4e.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_comapSubschemeIso_hom_comp
import Theorems.hex_5b.hex_dd.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_isSmoothDivisor_comap_preimageOpensIso
import Theorems.hex_ac.hex_a1.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_nonzeroOnComponents_comap_iso
import Theorems.hex_c1.hex_64.Thm_FunctorialResolution_EmbeddedResolution_orderAtLeastLocus_comap_iso_hom_eq_preimage
import Theorems.hex_c9.hex_ce.Thm_FunctorialResolution_EmbeddedResolution_orderAtLeastLocus_one
import Theorems.hex_62.hex_fc.Thm_P2M_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_preimageOpens___comp_hom_f1bb1018df42
import Theorems.hex_d3.hex_e2.Thm_P2M_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_subscheme__comp_preimageOpens___comp_hom_9a5e14078df8

attribute [reassoc] FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport.subschemeι_comp_preimageOpens_ι_comp_hom
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace PrincipalizationIsoTransport
private theorem coe_support_comap_iso {X Y : Scheme.{u}} (g : X ≅ Y) (J : Y.IdealSheafData) :
    ((J.comap g.hom).support : Set ↥X) = ⇑g.hom.base ⁻¹' (J.support : Set ↥Y) := by
  have h := orderAtLeastLocus_comap_iso_hom_eq_preimage g J 1
  rw [orderAtLeastLocus_one, orderAtLeastLocus_one] at h
  exact h
end PrincipalizationIsoTransport
end FunctorialResolution.EmbeddedResolution
end
end
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace PrincipalizationIsoTransport
private theorem eq_none_of_map_comap_eq_none {X Y : Scheme.{u}} (g : X ≅ Y)
    {o : Option Y.IdealSheafData} (h : o.map (fun J => J.comap g.hom) = Option.none) :
    o = Option.none := by
  cases o with
  | none => rfl
  | some a => simp at h
end PrincipalizationIsoTransport
end FunctorialResolution.EmbeddedResolution
end
end
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace PrincipalizationIsoTransport
private theorem exists_eq_some_of_map_comap_eq_some {X Y : Scheme.{u}} (g : X ≅ Y)
    {o : Option Y.IdealSheafData} {b : X.IdealSheafData}
    (h : o.map (fun J => J.comap g.hom) = Option.some b) :
    ∃ a, o = Option.some a ∧ a.comap g.hom = b := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩
end PrincipalizationIsoTransport
end FunctorialResolution.EmbeddedResolution
end
end
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace PrincipalizationIsoTransport
private theorem comap_preimageOpens_ι_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) :
    (A.comap e.hom).comap (preimageOpens e V).ι = (A.comap V.ι).comap (preimageOpensIso e V).hom := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, preimageOpens_ι_comp_hom]
end PrincipalizationIsoTransport
end FunctorialResolution.EmbeddedResolution
end
end
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace PrincipalizationIsoTransport
private theorem comap_subschemeι_comap_iso {X Y : Scheme.{u}} (r : X ≅ Y) (B : Y.IdealSheafData)
    (A : Y.IdealSheafData) :
    (A.comap r.hom).comap (B.comap r.hom).subschemeι
      = (A.comap B.subschemeι).comap (comapSubschemeIso r B).hom := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    comapSubschemeIso_hom_comp]
end PrincipalizationIsoTransport
end FunctorialResolution.EmbeddedResolution
end
end
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace PrincipalizationIsoTransport
private theorem preimage_base_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Set ↥Z) :
    ⇑(f ≫ g).base ⁻¹' S = ⇑f.base ⁻¹' (⇑g.base ⁻¹' S) := by
  ext x
  simp
end PrincipalizationIsoTransport
end FunctorialResolution.EmbeddedResolution
end
end
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace PrincipalizationIsoTransport
private theorem preimage_comap_subschemeι_preimageOpens_comp {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (B : V.toScheme.IdealSheafData) (Mem : Set ↥Y) :
    ⇑((B.comap (preimageOpensIso e V).hom).subschemeι ≫ (preimageOpens e V).ι).base ⁻¹'
        (⇑e.hom.base ⁻¹' Mem)
      = ⇑(comapSubschemeIso (preimageOpensIso e V) B).hom.base ⁻¹'
        (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem) := by
  rw [← _root_.FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport.preimage_base_comp, ← _root_.FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport.preimage_base_comp, Category.assoc, subschemeι_comp_preimageOpens_ι_comp_hom]
end PrincipalizationIsoTransport
end FunctorialResolution.EmbeddedResolution
end
end
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace PrincipalizationIsoTransport
private theorem exists_isOpen_comap_eq_comap_preimageOpensIso {W W' : Scheme.{u}} (e : W' ≅ W) (N : W.IdealSheafData)
    (Mem : Set ↥W) (V : W.Opens) (B : V.toScheme.IdealSheafData)
    (Jz : B.subscheme.IdealSheafData)
    (h : ∀ x : ↥B.subscheme, (B.subschemeι ≫ V.ι).base x ∉ Mem →
      ∃ O : B.subscheme.Opens, x ∈ O ∧
        Jz.comap O.ι = ((N.comap V.ι).comap B.subschemeι).comap O.ι)
    (x : ↥(B.comap (preimageOpensIso e V).hom).subscheme)
    (hx : ((B.comap (preimageOpensIso e V).hom).subschemeι ≫ (preimageOpens e V).ι).base x
      ∉ ⇑e.hom.base ⁻¹' Mem) :
    ∃ O : (B.comap (preimageOpensIso e V).hom).subscheme.Opens, x ∈ O ∧
      (Jz.comap (comapSubschemeIso (preimageOpensIso e V) B).hom).comap O.ι =
        (((N.comap e.hom).comap (preimageOpens e V).ι).comap
          (B.comap (preimageOpensIso e V).hom).subschemeι).comap O.ι := by
  have hx' : (B.subschemeι ≫ V.ι).base
      ((comapSubschemeIso (preimageOpensIso e V) B).hom.base x) ∉ Mem := by
    intro hmem
    apply hx
    have hmem2 : x ∈ ⇑(comapSubschemeIso (preimageOpensIso e V) B).hom.base ⁻¹'
        (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem) := hmem
    rw [← preimage_comap_subschemeι_preimageOpens_comp e V B Mem] at hmem2
    exact hmem2
  obtain ⟨O, hxO, hO⟩ := h ((comapSubschemeIso (preimageOpensIso e V) B).hom.base x) hx'
  refine ⟨preimageOpens (comapSubschemeIso (preimageOpensIso e V) B) O, hxO, ?_⟩
  rw [comap_preimageOpens_ι_comap_iso, comap_preimageOpens_ι_comap_iso, comap_subschemeι_comap_iso, comap_preimageOpens_ι_comap_iso, hO]
end PrincipalizationIsoTransport
end FunctorialResolution.EmbeddedResolution
end
end
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace PrincipalizationIsoTransport
private theorem isOpen_preimage_support_comap_preimageOpensIso {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) (B : V.toScheme.IdealSheafData)
    (h : IsOpen (⇑B.subschemeι.base ⁻¹' ((A.comap V.ι).support : Set ↥V.toScheme))) :
    IsOpen (⇑(B.comap (preimageOpensIso e V).hom).subschemeι.base ⁻¹'
      (((A.comap e.hom).comap (preimageOpens e V).ι).support :
        Set ↥(preimageOpens e V).toScheme)) := by
  rw [comap_preimageOpens_ι_comap_iso, coe_support_comap_iso (preimageOpensIso e V) (A.comap V.ι), ← _root_.FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport.preimage_base_comp,
    ← comapSubschemeIso_hom_comp, _root_.FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport.preimage_base_comp]
  exact h.preimage (comapSubschemeIso (preimageOpensIso e V) B).hom.continuous
end PrincipalizationIsoTransport
end FunctorialResolution.EmbeddedResolution
end
end
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace PrincipalizationIsoTransport
private theorem principalizationCertificate_comap_preimageOpensIso {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (e : W' ≅ W) (Z : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (V : W.Opens) (B : V.toScheme.IdealSheafData)
    (Jz : B.subscheme.IdealSheafData)
    (h : ∀ (T : Scheme.{u}) (f : T ≅ B.subscheme),
      PrincipalizationCertificate T (f.hom ≫ B.subschemeι ≫ V.ι ≫ p) (Jz.comap f.hom) μ
        (⇑f.hom.base ⁻¹' (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem))
        (((Z.comap V.ι).comap B.subschemeι).comap f.hom)) :
    PrincipalizationCertificate (B.comap (preimageOpensIso e V).hom).subscheme
      ((B.comap (preimageOpensIso e V).hom).subschemeι ≫ (preimageOpens e V).ι ≫ e.hom ≫ p)
      (Jz.comap (comapSubschemeIso (preimageOpensIso e V) B).hom) μ
      (⇑((B.comap (preimageOpensIso e V).hom).subschemeι ≫ (preimageOpens e V).ι).base ⁻¹'
        (⇑e.hom.base ⁻¹' Mem))
      (((Z.comap e.hom).comap (preimageOpens e V).ι).comap
        (B.comap (preimageOpensIso e V).hom).subschemeι) := by
  have ht := h (B.comap (preimageOpensIso e V).hom).subscheme (comapSubschemeIso (preimageOpensIso e V) B)
  rw [← subschemeι_comp_preimageOpens_ι_comp_hom_assoc, ← preimage_comap_subschemeι_preimageOpens_comp, ← comap_subschemeι_comap_iso,
    ← comap_preimageOpens_ι_comap_iso] at ht
  exact ht
end PrincipalizationIsoTransport
end FunctorialResolution.EmbeddedResolution
end
end
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace PrincipalizationIsoTransport
private theorem support_comap_iso_subset_of_subset {X Y : Scheme.{u}} (g : X ≅ Y)
    {A B : Y.IdealSheafData} (h : (A.support : Set ↥Y) ⊆ (B.support : Set ↥Y)) :
    ((A.comap g.hom).support : Set ↥X) ⊆ ((B.comap g.hom).support : Set ↥X) := by
  rw [coe_support_comap_iso, coe_support_comap_iso]
  exact Set.preimage_mono h
end PrincipalizationIsoTransport
end FunctorialResolution.EmbeddedResolution
end
end
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace PrincipalizationIsoTransport
private theorem support_comap_preimageOpens_subset {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) (B : V.toScheme.IdealSheafData)
    (h : ((A.comap V.ι).support : Set ↥V.toScheme) ⊆ (B.support : Set ↥V.toScheme)) :
    (((A.comap e.hom).comap (preimageOpens e V).ι).support :
        Set ↥(preimageOpens e V).toScheme)
      ⊆ ((B.comap (preimageOpensIso e V).hom).support : Set ↥(preimageOpens e V).toScheme) := by
  rw [comap_preimageOpens_ι_comap_iso]
  exact support_comap_iso_subset_of_subset (preimageOpensIso e V) h
end PrincipalizationIsoTransport
end FunctorialResolution.EmbeddedResolution
end
end
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
theorem isoInvariantOrderCertificateDescend : OrderCertificateIsoInvariantOfMaxContact.{u} := by
  intro k inst W p N μ Mem Z U hU H hH hNsubH hZH J hJnone hJcomp hJloc hJcert hJtrans W' e
  have hsupp : ∀ z' : ↥W', z' ∈ (Z.comap e.hom).support → e.hom.base z' ∈ Z.support := by
    intro z' hz'
    have h1 : z' ∈ ((Z.comap e.hom).support : Set ↥W') := hz'
    rw [PrincipalizationIsoTransport.coe_support_comap_iso e Z] at h1
    exact h1
  refine OrderCertificate.descend
    (fun z' hz' => PrincipalizationIsoTransport.preimageOpens e (U (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => hU (e.hom.base z') (hsupp z' hz'))
    (fun z' hz' => (H (e.hom.base z') (hsupp z' hz')).comap
      (preimageOpensIso e (U (e.hom.base z') (hsupp z' hz'))).hom)
    (fun z' hz' => PrincipalizationIsoTransport.isSmoothDivisor_comap_preimageOpensIso p e
      (U (e.hom.base z') (hsupp z' hz')) (H (e.hom.base z') (hsupp z' hz'))
      (hH (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => PrincipalizationIsoTransport.support_comap_preimageOpens_subset e
      (U (e.hom.base z') (hsupp z' hz')) N (H (e.hom.base z') (hsupp z' hz'))
      (hNsubH (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => PrincipalizationIsoTransport.support_comap_preimageOpens_subset e
      (U (e.hom.base z') (hsupp z' hz')) Z (H (e.hom.base z') (hsupp z' hz'))
      (hZH (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => (J (e.hom.base z') (hsupp z' hz')).map
      (fun Jz => Jz.comap (PrincipalizationIsoTransport.comapSubschemeIso
        (preimageOpensIso e (U (e.hom.base z') (hsupp z' hz')))
        (H (e.hom.base z') (hsupp z' hz'))).hom))
    ?_ ?_ ?_ ?_
  · intro z' hz' hnone
    refine PrincipalizationIsoTransport.isOpen_preimage_support_comap_preimageOpensIso e (U (e.hom.base z') (hsupp z' hz')) Z
      (H (e.hom.base z') (hsupp z' hz'))
      (hJnone (e.hom.base z') (hsupp z' hz') ?_)
    exact PrincipalizationIsoTransport.eq_none_of_map_comap_eq_none _ hnone
  · intro z' hz' Jz' heq
    obtain ⟨Jz, hJz, rfl⟩ := PrincipalizationIsoTransport.exists_eq_some_of_map_comap_eq_some _ heq
    exact PrincipalizationIsoTransport.nonzeroOnComponents_comap_iso _ Jz
      (hJcomp (e.hom.base z') (hsupp z' hz') Jz hJz)
  · intro z' hz' Jz' heq x hx
    obtain ⟨Jz, hJz, rfl⟩ := PrincipalizationIsoTransport.exists_eq_some_of_map_comap_eq_some _ heq
    exact PrincipalizationIsoTransport.exists_isOpen_comap_eq_comap_preimageOpensIso e N Mem (U (e.hom.base z') (hsupp z' hz'))
      (H (e.hom.base z') (hsupp z' hz')) Jz
      (hJloc (e.hom.base z') (hsupp z' hz') Jz hJz) x hx
  · intro z' hz' Jz' heq
    obtain ⟨Jz, hJz, rfl⟩ := PrincipalizationIsoTransport.exists_eq_some_of_map_comap_eq_some _ heq
    exact PrincipalizationIsoTransport.principalizationCertificate_comap_preimageOpensIso p e Z μ Mem (U (e.hom.base z') (hsupp z' hz'))
      (H (e.hom.base z') (hsupp z' hz')) Jz
      (hJtrans (e.hom.base z') (hsupp z' hz') Jz hJz)
end FunctorialResolution.EmbeddedResolution
end
end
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
open FunctorialResolution FunctorialResolution.EmbeddedResolution
theorem solution {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {p' : W' ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (e : W' ≅ W) (hp : p' = e.hom ≫ p) (h : PrincipalizationCertificate W p I m Mem Z) :
    PrincipalizationCertificate W' p' (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  exact PrincipalizationCertificate.comap_iso_of_eq isoInvariantOrderCertificateDescend e hp h
