-- Prove2me | solution 1 for GlobalTheory.Poinc.OrbTrace.sum_orbit_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:41:56.41093+00:00
-- url     : https://prove2.me/submissions/d61ae7d4-ef13-4f28-b1f5-3ac3455d8320

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_0f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonal
import Definitions.hex_d8.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_FinitePosDefFormSublevel
import Definitions.hex_0c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSums
import Theorems.hex_a0.hex_bc.Thm_GlobalTheory_Poinc_OrbTrace_cm_refl
import Theorems.hex_ac.hex_a2.Thm_GlobalTheory_Poinc_OrbTrace_cm_symm
import Theorems.hex_bd.hex_c0.Thm_GlobalTheory_Poinc_OrbTrace_cm_trans
import Theorems.hex_d4.hex_70.Thm_GlobalTheory_Poinc_OrbTrace_cm_map
import Theorems.hex_d8.hex_22.Thm_GlobalTheory_Poinc_OrbTrace_cm_of_det
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.OrbTrace
variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {N : ℕ}
variable {O : Type} [CommRing O] [Module O X] [Module O X'] {N₁ : ℕ}
open Classical
namespace GlobalTheory.Poinc.OrbTrace
theorem _root_.solution [Module.Free ℤ X] [Module.Finite ℤ X] {m s : ℕ} {K : Type} [CommRing K] {a : Fin m × Fin s → X}
    (C : Finset (Fin m × Fin s → X))
    (hC1 : ∀ c ∈ C, c ∈ orbit O N₁ N LinearMap.id a) (hC2 : ∀ c ∈ C, ∀ c' ∈ C, (∀ i, CongMod N (c i) (c' i)) → c = c')
    (hC3 : ∀ μ ∈ orbit O N₁ N LinearMap.id a, ∃ c ∈ C, ∀ i, CongMod N (c i) (μ i)) (k : X →ₗ[ℤ] X')
    (hk : IsUnimodMod O N k) (T : Finset (Fin s → X')) (S : Finset (Fin m × Fin s → X'))
    (hS : ∀ μ, μ ∈ S ↔ μ ∈ orbit O N₁ N k a ∧ ∀ i, (fun u => μ (i, u)) ∈ T) (t : Fin m → (Fin s → X') → K) :
    ∑ μ ∈ S, ∏ i, t i (fun u => μ (i, u)) =
      ∑ c ∈ C, ∏ i, ∑ ν ∈ T.filter (fun ν => ∀ u, CongMod N (ν u) (k (c (i, u)))), t i ν := by
  have hinj : ∀ x y, CongMod N (k x) (k y) → CongMod N x y := by
    obtain ⟨-, ε, hε⟩ := hk
    intro x y h
    exact cm_of_det _ hε (cm_map ε.toLinearMap h)
  have step : ∀ c ∈ C, ∏ i, ∑ ν ∈ T.filter (fun ν => ∀ u, CongMod N (ν u) (k (c (i, u)))), t i ν =
      ∑ μ ∈ S, if (∀ j, CongMod N (μ j) (k (c j))) then ∏ i, t i (fun u => μ (i, u)) else 0 := by
    intro c hc
    rw [Finset.prod_univ_sum, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij' (fun μ _ i u => μ (i, u)) (fun x _ j => x j.1 j.2) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl)
    · intro μ hμ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hμ
      exact Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨((hS μ).1 h1).2 i, fun u => h2 _⟩
    · intro x hx
      have hx' := fun i => Finset.mem_filter.1 (Fintype.mem_piFinset.1 hx i)
      refine Finset.mem_filter.2 ⟨(hS _).2 ⟨?_, fun i => (hx' i).1⟩, fun j => (hx' j.1).2 j.2⟩
      obtain ⟨γ, g1, g2, g3, g4⟩ := hC1 c hc
      exact ⟨γ, g1, g2, g3, fun j => cm_trans ((hx' j.1).2 j.2) (cm_map k (g4 j))⟩
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨γ, g1, g2, g3, g4⟩ := ((hS μ).1 hμ).1
  obtain ⟨c, hc, hc'⟩ := hC3 (fun j => γ (a j)) ⟨γ, g1, g2, g3, fun j => cm_refl _⟩
  have hμc : ∀ j, CongMod N (μ j) (k (c j)) := fun j => cm_trans (g4 j) (cm_map k (cm_symm (hc' j)))
  rw [Finset.sum_eq_single_of_mem c hc, if_pos hμc]
  intro c' hc'' hne
  rw [if_neg]
  intro h
  exact hne (hC2 _ hc'' _ hc fun j => hinj _ _ (cm_trans (cm_symm (h j)) (hμc j)))
end GlobalTheory.Poinc.OrbTrace
