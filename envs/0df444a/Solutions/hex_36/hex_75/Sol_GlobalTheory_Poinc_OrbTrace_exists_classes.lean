-- Prove2me | solution 1 for GlobalTheory.Poinc.OrbTrace.exists_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:14:41.996272+00:00
-- url     : https://prove2.me/submissions/8dfbc8c0-0338-4770-a755-4b1635a15903

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_0f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonal
import Definitions.hex_d8.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_FinitePosDefFormSublevel
import Definitions.hex_0c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSums
import Theorems.hex_bd.hex_c0.Thm_GlobalTheory_Poinc_OrbTrace_cm_trans
import Theorems.hex_7a.hex_54.Thm_GlobalTheory_Poinc_OrbTrace_exists_rep
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_91.hex_1f.Thm_GlobalTheory_GroupGlue_exists_rep
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_b9.hex_44.Thm_GlobalTheory_LevelCover_exists_rep
import Theorems.hex_6f.hex_60.Thm_GlobalTheory_MatchParts_exists_rep
import Theorems.hex_ab.hex_e2.Thm_GlobalTheory_PerfectPairing_exists_rep
import Theorems.hex_7d.hex_85.Thm_GlobalTheory_PointUnif_IsExp_exists_rep
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d1.hex_c5.Thm_GlobalTheory_SimLift_exists_rep
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_5a.hex_01.Thm_GlobalTheory_ThetaRational_exists_rep
import Theorems.hex_f7.hex_e8.Thm_GlobalTheory_UU_Weight_exists_rep
import Theorems.hex_0c.hex_50.Thm_GlobalTheory_WeightPoint_exists_rep
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_06.hex_65.Thm_GlobalTheory_ZH_WeightZeroUnit_exists_rep
import Theorems.hex_f1.hex_e1.Thm_GlobalTheory_ZJ_KerSubgroup_exists_rep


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
namespace GlobalTheory.Poinc.OrbTrace
theorem _root_.solution [Module.Free ℤ X] [Module.Finite ℤ X] (hN : 1 ≤ N) {ι : Type} [Fintype ι] (a : ι → X) :
    ∃ C : Finset (ι → X), (∀ c ∈ C, c ∈ orbit O N₁ N LinearMap.id a) ∧
      (∀ c ∈ C, ∀ c' ∈ C, (∀ i, CongMod N (c i) (c' i)) → c = c') ∧
      (∀ μ ∈ orbit O N₁ N LinearMap.id a, ∃ c ∈ C, ∀ i, CongMod N (c i) (μ i)) := by
  obtain ⟨r, h1, h2, h3⟩ := exists_rep (X := X) hN
  have hfin : {c : ι → X | (∀ i, r (c i) = c i) ∧ c ∈ orbit O N₁ N LinearMap.id a}.Finite :=
    (Set.Finite.pi' (fun _ : ι => h3)).subset fun c hc i => ⟨_, hc.1 i⟩
  refine ⟨hfin.toFinset, fun c hc => (hfin.mem_toFinset.1 hc).2, fun c hc c' hc' h => ?_, fun μ hμ => ?_⟩
  · funext i
    rw [← (hfin.mem_toFinset.1 hc).1 i, ← (hfin.mem_toFinset.1 hc').1 i]
    exact h2 _ _ (h i)
  · refine ⟨fun i => r (μ i), hfin.mem_toFinset.2 ⟨fun i => h2 _ _ (h1 _), ?_⟩, fun i => h1 _⟩
    obtain ⟨γ, g1, g2, g3, g4⟩ := hμ
    exact ⟨γ, g1, g2, g3, fun i => cm_trans (h1 _) (g4 i)⟩
end GlobalTheory.Poinc.OrbTrace
