-- Prove2me | solution 1 for GlobalTheory.LieLatCompare.mem_eig_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:22:15.864322+00:00
-- url     : https://prove2.me/submissions/d231acd3-b91b-47d4-9d23-b833b290a285

import Mathlib
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LieLatCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (OAct Host Datum SAB SABMap DetCond LieMult IsLieEigen epsPt epsScale Sp)
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {n : ℕ}
  {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G}
namespace GlobalTheory.LieLatCompare
theorem _root_.solution (hx : IsUnivChart G n x) {k : Type} [Field k] [Algebra R k] (hB : CoordBC hx k) {O : Type}
    [CommRing O] (act : OAct O G) (τ : O →+* k) (c : Fin n → k) :
    c ∈ (⨅ a, LinearMap.ker (extendLin k (lieAct hx act a) - τ a • LinearMap.id) : Submodule k (Fin n → k)) ↔
      ∀ a, tvecOver x c ≫ act.act a = spMap (scaleOver R (τ a)) ≫ tvecOver x c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hB
  have inj : Function.Injective (tvecOver x : (Fin n → k) → _) := fun c c' h => (h2 _ (h1 c)).unique rfl h
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]
  refine forall_congr' fun a => ?_
  have := act.hom a
  rw [h5, ← h4, inj.eq_iff, lieAct]
end GlobalTheory.LieLatCompare
