-- Prove2me | solution 1 for GlobalTheory.TrueGeo.BddFin.exists_bound_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:51:48.413575+00:00
-- url     : https://prove2.me/submissions/30d91d48-33c9-409c-b1ce-bd0a3c74480f

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
import Theorems.hex_7d.hex_33.Thm_GlobalTheory_TrueGeo_BddFin_exists_denom
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_44.hex_c9.Thm_GlobalTheory_ProjVar_CxExt_map_injective
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_58.hex_9b.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_fnOf
import Theorems.hex_3f.hex_07.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_mul
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.BddFin
open SmallSec
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.TrueGeo.BddFin
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Sp (𝓞 F)) {W : X.Opens} (hW : IsAffineOpen W)
    {x : X} (hxW : x ∈ W) (h : X.functionField) (hgen : ∀ z ∈ W, (p z).asIdeal = ⊥ → RegAt z h) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ ∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (yt : Sp e.O ⟶ X),
      (spMap e.O.subtype ≫ yt) ≫ p =
        spMap (algebraMap F (AlgebraicClosure F)) ≫ spMap (algebraMap (𝓞 F) F) →
      RegAt (below (spMap e.O.subtype ≫ yt)) h → ⊤ ≤ yt ⁻¹ᵁ W →
      NumberField.HeightOneSpectrum.adicAbv F v a * e.w (valAt (spMap e.O.subtype ≫ yt) h) ≤ 1 := by
  let ρ := Spec.preimage (hW.fromSpec ≫ p)
  have hρ : Spec.map ρ = hW.fromSpec ≫ p := Spec.map_preimage _
  have hP (P : PrimeSpectrum Γ(X, W)) : (p (hW.fromSpec P)).asIdeal = P.asIdeal.comap ρ.hom :=
    congrArg (fun q : Spec Γ(X, W) ⟶ Sp (𝓞 F) => (q P).asIdeal) hρ.symm
  have hPW (P : PrimeSpectrum Γ(X, W)) : hW.fromSpec P ∈ W := hW.range_fromSpec.le ⟨P, rfl⟩
  obtain ⟨a, ha, b, hab⟩ := exists_denom ρ.hom (fnOf W (gen_mem hxW)) h fun P hPp hP0 => by
    obtain ⟨c, rfl⟩ := hgen _ (hPW ⟨P, hPp⟩) ((hP ⟨P, hPp⟩).trans hP0)
    let := X.presheaf.algebra_section_stalk (⟨_, hPW ⟨P, hPp⟩⟩ : W)
    have := hW.isLocalization_stalk' ⟨P, hPp⟩ (hPW ⟨P, hPp⟩)
    obtain ⟨⟨b, a⟩, e⟩ := @IsLocalization.surj _ _ P.primeCompl _ _ _ this c
    refine ⟨a, a.2, b, ?_⟩
    rw [← algebraMap_germ (hPW ⟨P, hPp⟩), ← algebraMap_germ (hPW ⟨P, hPp⟩), ← map_mul, mul_comm]
    exact congrArg _ e
  refine ⟨a, ha, fun v e yt hy hr hyt => ?_⟩
  have h₁ : below (spMap e.O.subtype ≫ yt) ∈ W :=
    hyt (x := spMap e.O.subtype (IsLocalRing.closedPoint _)) trivial
  have h₂ := (Points.le_preimage_iff _ _).2 h₁
  have h₃ : valAt (spMap e.O.subtype ≫ yt) (fnOf W (gen_mem hxW) (ρ.hom a)) =
      algebraMap F (AlgebraicClosure F) a := by
    rw [valAt_fnOf h₁, Points.valR_eq _ _ h₂]
    have h₄ := Points.specMap_valMap_fromSpec hW _ h₂
    rw [← h₄, Category.assoc, ← hρ, ← Spec.map_comp, ← Spec.map_comp] at hy
    exact congrArg (fun q => q.hom a) (Spec.map_injective hy)
  rw [← e.w_alg, ← h₃, ← map_mul, ← valAt_mul (regAt_fnOf h₁ _ _) hr, hab, valAt_fnOf h₁,
    Points.valR_spMap_comp _ _ _ hyt]
  exact (e.mem_O _).1 (Subtype.coe_prop _)
end GlobalTheory.TrueGeo.BddFin
