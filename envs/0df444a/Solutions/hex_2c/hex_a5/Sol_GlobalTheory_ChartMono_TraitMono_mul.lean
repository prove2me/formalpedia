-- Prove2me | solution 1 for GlobalTheory.ChartMono.TraitMono.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:13:08.159725+00:00
-- url     : https://prove2.me/submissions/d03a4817-aca3-477c-9b36-1d1616b99c4b

import Mathlib
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMem
import Definitions.hex_d4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedUniformization
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.ChartMono
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.ChartMono
namespace TraitMono
theorem _root_.solution {Dg : DegPre R} {ℓ ℓ' : LinearMap.BilinForm ℤ Dg.X →ₗ[ℤ] ℤ} {h h' : R}
    (H : TraitMono Dg ℓ h) (H' : TraitMono Dg ℓ' h') (hn : ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W],
      CDvr W → ∀ ϖ : W, Irreducible ϖ → ∀ (f : R →+* W) (be : LinearMap.BilinForm ℤ Dg.X), (∀ y z, be y z = be z y) →
      FormAt Dg f ϖ be → 0 ≤ ℓ be ∧ 0 ≤ ℓ' be) : TraitMono Dg (ℓ + ℓ') (h * h') := by
  intro W _ _ _ hW ϖ hϖ f be hs hf k hk
  obtain ⟨h1, h2⟩ := hn W hW ϖ hϖ f be hs hf
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h1
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le h2
  have hk' : k = a + b := by
    have : (k : ℤ) = a + b := by rw [hk, LinearMap.add_apply, ha, hb]
    exact_mod_cast this
  rw [map_mul, hk', pow_add]
  exact (H W hW ϖ hϖ f be hs hf a ha.symm).mul_mul (H' W hW ϖ hϖ f be hs hf b hb.symm)
end TraitMono
end GlobalTheory.ChartMono
