-- Prove2me | Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:02:38.834466+00:00
-- url     : https://prove2.me/theorems/721ca614-a171-46fc-be97-2db12ee6f846
-- title:
--   Weilfun Core
-- statement:
--   Definitions and structural lemmas for Weilfun Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/WeilfunCore.lean

import Mathlib
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cubN
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of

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
namespace PositivityTheory.HtPt.Weilfun
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
section Alg
variable {A U : Type} [CommGroup A] [CommGroup U]
def wq (θ : A → A → A → U) (N : ℕ) (x z : A) : U := cubN θ N 1 z x * (cubN θ N 1 x z)⁻¹
end Alg
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
theorem exists_weilUnit (c : CubicalStr G L) (N : ℕ) {T : Over S} (x y : T ⟶ G) (hx : x ^ N = 1) (hy : y ^ N = 1) :
    ∃ u : (Γ(T.left, ⊤))ˣ, ∀ (T' : Over S) (ρ : T' ⟶ T) (z : T'.left) (J), Good L.L z J →
      gm ρ.left z ⊤ u = wq (cubV c z J) N (ρ ≫ x) (ρ ≫ y) := by
  obtain ⟨t₁, ht₁, hv₁⟩ := exists_cubN c (1 : T ⟶ G) y x N
  obtain ⟨t₂, ht₂, hv₂⟩ := exists_cubN c (1 : T ⟶ G) x y N
  obtain ⟨t, -, hv⟩ := exists_gen L.isLB (K' := PEmpty) (φ' := PEmpty.elim) (ε' := PEmpty.elim) (fun U _ h => by
      refine (Fintype.prod_sum_type _).trans (Eq.trans ?_ (Fintype.prod_empty _).symm)
      simp only [Sum.elim_inl, Sum.elim_inr, hx, hy, _root_.one_mul, mul_comm y x]
      apply Additive.ofMul.injective
      simp [Fin.prod_univ_succ, ofMul_mul, ofMul_inv, ofMul_pow]
      module)
    (LB.mulGen L.L _ _ _ _ t₁ (LB.invGen L.L _ _ t₂))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ ht₁ (DVR.invGen_isGen _ _ _ _ ht₂))
  have le : (⊤ : T.left.Opens) ≤ LB.wchart L.L (PEmpty.elim : PEmpty → (T.left ⟶ G.left)) PEmpty.elim := fun _ _ =>
    Set.mem_iInter.2 fun k => k.elim
  refine ⟨res le (t.s PEmpty.elim), fun T' ρ z J hJ => ?_⟩
  have h1 : ρ ≫ (1 : T ⟶ G) = 1 := map_one (preHom ρ)
  have e : val t ρ.left z J = wq (cubV c z J) N (ρ ≫ x) (ρ ≫ y) := by
    rw [hv _ ρ.left z J hJ, val_mul hJ, val_inv, hv₁ T' ρ z J hJ, hv₂ T' ρ z J hJ, h1]; rfl
  rw [← e, val_of t ρ.left z J PEmpty.elim (fun k => k.elim)]
  exact gm_res ρ.left z le trivial _
def weilUnit (c : CubicalStr G L) (N : ℕ) (T : Over S) (x y : T ⟶ G) (hx : x ^ N = 1) (hy : y ^ N = 1) :
    (Γ(T.left, ⊤))ˣ := (exists_weilUnit c N x y hx hy).choose
end PositivityTheory.HtPt.Weilfun


