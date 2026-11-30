-- Prove2me | solution 1 for GlobalTheory.TorsionTranslate.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:57:11.293382+00:00
-- url     : https://prove2.me/submissions/901d400a-09f5-4e9b-8073-b48e21316536

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_e3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorsionTranslate
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.TorsionTranslate
theorem _root_.solution {R : Type} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (a : ∀ e : ℕ, R ⧸ I ^ (e + 1))
    (h : ∀ e, Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (e + 1))) (a (e + 1)) = a e) :
    ∃ u : R, ∀ e, Ideal.Quotient.mk (I ^ (e + 1)) u = a e := by
  choose b hb using fun e => Ideal.Quotient.mk_surjective (a e)
  have h1 : ∀ e, b (e + 1) - b e ∈ I ^ (e + 1) := fun e => by
    rw [← Ideal.Quotient.eq, hb, ← h e, ← hb, Ideal.Quotient.factor_mk]
  have h2 : ∀ m n, m ≤ n → b n - b m ∈ I ^ (m + 1) := fun m n hmn => by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have := (I ^ (m + 1)).add_mem (Ideal.pow_le_pow_right (by omega) (h1 n)) ih
      rwa [sub_add_sub_cancel] at this
  obtain ⟨u, hu⟩ := IsPrecomplete.prec (IsAdicComplete.toIsPrecomplete (I := I) (M := R)) (f := b) (fun {m n} hmn => by
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, ← neg_sub, neg_mem_iff]
    exact Ideal.pow_le_pow_right (Nat.le_succ m) (h2 m n hmn))
  refine ⟨u, fun e => ?_⟩
  have := hu (e + 1)
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at this
  rw [← hb, Ideal.Quotient.eq]
  have := (I ^ (e + 1)).sub_mem (h1 e) this
  rwa [sub_sub_sub_cancel_left] at this
end GlobalTheory.TorsionTranslate
