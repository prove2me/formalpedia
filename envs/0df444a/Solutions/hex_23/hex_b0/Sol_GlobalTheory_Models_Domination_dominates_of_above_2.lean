-- Prove2me | solution 2 for GlobalTheory.Models.Domination.dominates_of_above
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:03:01.258072+00:00
-- url     : https://prove2.me/submissions/10c56cac-3cdc-45ba-b447-0816689df65e

import Mathlib
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_10.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelDominatedOfMapToBaseModel
import Definitions.hex_5b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseModelLevelChange
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_9d.hex_af.Thm_GlobalTheory_Models_Domination_dominates_of_map_to_base
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.Domination
namespace GlobalTheory.Models.Domination
theorem _root_.solution : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N) (l₀ l : Level H) (B : BaseModel T l₀) (c : Coeff l) (R O' : Type) [CommRing R] [CommRing O'] (ω : R →+* c.F) (β' : O' →+* c.F) (bR : RZ H (n * l₀.M) 1 →+* R) (C : Model (Xo l) c ω) (Y' : Model (Xo l) c β') (b' : R →+* O') (k : KA l₀ →+* c.F) (r : (Xo l).XF c ⟶ (Xo l₀).X) (ν : SABMap C.oF.t (Xo l₀).univ.t r), r ≫ (Xo l₀).s = pullback.snd _ _ ≫ spMap k → IsInc (KA l₀).val.toRingHom c.F.val.toRingHom k → LevComp C.oF (Xo l₀).univ r ν → (ofModel C).Above B.C bR r ν → IsDedFrac ω → IsDedFrac β' → β'.comp b' = ω → Raises B Y' → Dominates C Y' b' := by
  intro L₁ L₂ L₃ E _ _ _ H D Xo n N T l₀ l B c R O' _ _ ω β' bR C Y' b' k r ν hr hk hlev A hω hβ' hb hR
  obtain ⟨_, _, _, _, _, m₁, -⟩ := sabPull Out.CubePf.cubePull (pullback.fst C.s (spMap b')) C.t
  obtain ⟨m₂, hm₂⟩ := GlobalTheory.LevelCover.sab_comp m₁ A.mu rfl
  refine dominates_of_map_to_base L₁ L₂ L₃ E H D Xo n N T l₀ l B c R O' ω β' C Y' b' _ _ m₁ m₂ r ν k hω hβ' hb hR
    hlev hk hr (fun g hg => ?_) (fun y hy => ?_)
  · have hj : C.j ≫ A.π = r ≫ B.C.j := A.j_comm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.π) hg).trans hj)
  · have hφ : C.m.φ ≫ A.mu.φ = ν.φ ≫ B.C.m.φ := A.φ_comm
    rw [hm₂, ← Category.assoc, hy, hφ]
end GlobalTheory.Models.Domination
