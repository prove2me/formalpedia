-- Prove2me | Definitions.hex_2e.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicLiftGivesHolomorphicSection
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicLiftGivesHolomorphicSection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:56:46.532256+00:00
-- url     : https://prove2.me/theorems/2e856acc-41c9-5cc3-9847-f157a9aac3f0
-- title:
--   Holomorphic Lift Gives Holomorphic Section
-- statement:
--   Definitions and structural lemmas for Holomorphic Lift Gives Holomorphic Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicLiftGivesHolomorphicSection.lean

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_24.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueComplexPointUnder
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_33.hex_75.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_hom_ext
import Theorems.hex_ce.hex_e1.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_hom_ext
import Theorems.hex_20.hex_c3.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lift_pr
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit)
noncomputable section
namespace GlobalTheory.CompanionTheory.MixZ.Holo
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
section Chart
variable (c : ∀ k, Bk n k)
abbrev CoordIdx := {q : Σ k, Bk n k // q.2 ≠ c q.1}
abbrev CRing := MvPolynomial (CoordIdx c) ℤ
abbrev CSpec : Scheme.{0} := Spec (.of (CRing c))
def coordVal (k : Fin (m + 1)) (j : Bk n k) : CRing c :=
  if h : j = c k then 1 else X ⟨⟨k, j⟩, h⟩
def chartMap (k : Fin (m + 1)) : CSpec c ⟶ PSpace ℤ (n k) :=
  ofChartHom (c k) (CommRingCat.ofHom (R := Γ(PSpace ℤ (n k), chart ℤ (n k) (c k))) (S := CRing c)
    (chartLift (c k) (Int.castRingHom _) (coordVal c k)) ≫ (Scheme.ΓSpecIso (.of (CRing c))).inv)
theorem chartMap_top (k : Fin (m + 1)) : ⊤ ≤ chartMap c k ⁻¹ᵁ chart ℤ (n k) (c k) := ofChartHom_preimage _ _
def tau : CSpec c ⟶ MP ℤ m n :=
  GroundTheory.Arith.SchemeCoh.ProjSpace.lift m n (specZIsTerminal.from _) (chartMap c)
    fun _ => specZIsTerminal.hom_ext _ _
theorem tau_pr (k : Fin (m + 1)) : tau c ≫ prB n k = chartMap c k :=
  GroundTheory.Arith.SchemeCoh.ProjSpace.lift_pr m n _ _ _ k
theorem tau_le : ⊤ ≤ tau c ⁻¹ᵁ mchart c := fun x _ => Set.mem_iInter.2 fun k => by
  have h := chartMap_top c k (Set.mem_univ x)
  rw [← tau_pr] at h
  exact h
def rho : CRing c →+* Γ(MP ℤ m n, mchart c) :=
  (dehomog c).comp (rename (R := ℤ) (Subtype.val : CoordIdx c → Σ k, Bk n k)).toRingHom
def toC : (mchart c).toScheme ⟶ CSpec c :=
  (mchart c).toScheme.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (rho c) ≫ (mchart c).ι.appLE (mchart c) ⊤ (mchart c).ι_preimage_self.ge)
end Chart
end GlobalTheory.CompanionTheory.MixZ.Holo


