-- Prove2me | solution 1 for GlobalTheory.HeckeLiftsCompare.transport_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:52:46.632186+00:00
-- url     : https://prove2.me/submissions/24c41278-8cbc-449e-9bcb-3afd26730500

import Mathlib
import Definitions.hex_33.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LocalTransferIntertwiners
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LocalizationParts
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallExistsTransfer
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOpsIffHeckeLiftsAt
import Theorems.hex_48.hex_2e.Thm_GlobalTheory_HeckeLiftsCompare_isDC_image
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_92.hex_ad.Thm_GlobalTheory_HeckeParts_isDC_of_local
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.HeckeLiftsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HeckeLiftsCompare
theorem _root_.solution {H G : Type} [Group H] [Group G] (φ : H →* G) (N J₀ L₀ : Subgroup H) (J : Subgroup G)
    (q : H → Prop) (χ : J → ℂ) (χ₀ : H → ℂ)
    (hs : ∀ x, ∃ g ∈ N, φ g = x) (hJ : ∀ g, g ∈ N → (φ g ∈ J ↔ g ∈ J₀)) (hJN : ∀ g ∈ J₀, g ∈ N) (hLN : ∀ g ∈ L₀, g ∈ N)
    (hc : ∀ g g', g ∈ L₀ → q g' → Commute g g') (hχe : ∀ g (h : φ g ∈ J), χ ⟨φ g, h⟩ = χ₀ g)
    (hχ : ∀ g ∈ J₀, g ∈ L₀ → χ₀ g = 1)
    (hsp : ∀ k ∈ J₀, ∃ k₁ ∈ J₀, ∃ k₂ ∈ J₀, k₁ ∈ L₀ ∧ q k₂ ∧ k = k₁ * k₂)
    (hR : ∀ α ∈ L₀, ∃ R : Finset H, (∀ γ ∈ R, γ ∈ L₀) ∧ (∀ γ ∈ R, ∃ k₁ ∈ J₀ ⊓ L₀, ∃ k₂ ∈ J₀ ⊓ L₀, γ = k₁ * α * k₂) ∧
      ∀ y, (∃ k₁ ∈ J₀ ⊓ L₀, ∃ k₂ ∈ J₀ ⊓ L₀, y = k₁ * α * k₂) → ∃! γ, γ ∈ R ∧ γ⁻¹ * y ∈ J₀ ⊓ L₀) :
    HkB.LocSplit J (L₀.map φ) ∧ (∀ k : J, (k : G) ∈ L₀.map φ → χ k = 1) ∧
      ∀ x ∈ L₀.map φ, ∃ B : Finset G, (∀ a ∈ B, a ∈ L₀.map φ) ∧ Bridge.IsDC J x B := by
  classical
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := hs k
    obtain ⟨k₁, h₁, k₂, h₂, s₁, s₂, rfl⟩ := hsp g ((hJ g hg).1 hk)
    refine ⟨φ k₁, (hJ _ (hJN _ h₁)).2 h₁, φ k₂, (hJ _ (hJN _ h₂)).2 h₂, ⟨k₁, s₁, rfl⟩, map_mul _ _ _, ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    exact (hc l k₂ hl s₂).symm.map φ
  · rintro ⟨k, hk⟩ ⟨g, hg, hgk⟩
    obtain rfl : φ g = k := hgk
    rw [hχe, hχ g ((hJ g (hLN g hg)).1 hk) hg]
  · rintro _ ⟨α, hα, rfl⟩
    obtain ⟨Rr, r0, r1, r2⟩ := hR α hα
    have hdc : Bridge.IsDC J₀ α Rr := by
      refine HeckeParts.isDC_of_local hα r0 (fun k hk => ?_) r1 r2
      obtain ⟨k₁, h₁, k₂, h₂, s₁, s₂, rfl⟩ := hsp k hk
      exact ⟨k₁, h₁, k₂, h₂, s₁, hc α k₂ hα s₂, rfl⟩
    refine ⟨Rr.image φ, fun a ha => ?_, isDC_image φ N J₀ J hs hJ hJN (hLN α hα) (fun a ha => hLN a (r0 a ha)) hdc⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    exact ⟨a', r0 a' ha', rfl⟩
end GlobalTheory.HeckeLiftsCompare
