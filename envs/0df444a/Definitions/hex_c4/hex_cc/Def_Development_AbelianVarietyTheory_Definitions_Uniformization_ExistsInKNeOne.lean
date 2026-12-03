-- Prove2me | Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
-- name    : Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T05:37:03.530748+00:00
-- url     : https://prove2.me/theorems/c4cc131e-b3f8-5947-b145-9c0a2f9e43cf
-- title:
--   Exists In KNe One
-- statement:
--   Definitions and structural lemmas for Exists In KNe One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Uniformization/ExistsInKNeOne.lean

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_a3.hex_b5.Thm_GlobalTheory_KerPow_eq_one_of_locGen
import Theorems.hex_27.hex_6f.Thm_GlobalTheory_KerPow_locGen_iff
import Theorems.hex_49.hex_fb.Thm_GlobalTheory_KerPow_locGen_of_trivial
import Theorems.hex_05.hex_0e.Thm_GlobalTheory_KerPow_translPt_one
import Theorems.hex_08.hex_19.Thm_GlobalTheory_memKL_one
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UU
def InK {S : Scheme.{0}} (B : Over S) [GrpObj B] (L : LB B.left) {T : Over S} (x : T ⟶ B) : Prop :=
  ∀ p : T.left, ∃ V : T.left.Opens, p ∈ V ∧ ∃ c : LB.Gen ((translDiff B L x).pull ((fst T B).left ⁻¹ᵁ V).ι), c.IsGen
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] {L : LB B.left} {T T' : Over S}
theorem inK_iff_locGen (x : T ⟶ B) : InK B L x ↔
    KerPow.LocGen L (K := Fin 2) (fst T B).left ![(translPt B x).left, (snd T B).left] ![1, -1] :=
  KerPow.locGen_iff _ _ _
theorem inK_one (hL : L.IsLB) (T : Over S) : InK B L (1 : T ⟶ B) := memKL_one hL T
theorem InK.translate {x : T ⟶ B} (hx : InK B L x) (y : T ⟶ B) :
    KerPow.LocGen L (K := Fin 2) (fst T B).left ![(translPt B (x * y)).left, (translPt B y).left] ![1, -1] := by
  let τ : T ⊗ B ⟶ T ⊗ B := lift (fst T B) (translPt B y)
  have k₁ : τ ≫ fst T B = fst T B := lift_fst _ _
  have k₂ : τ ≫ snd T B = translPt B y := lift_snd _ _
  have k₃ : τ ≫ translPt B x = translPt B (x * y) := by
    change τ ≫ ((fst T B ≫ x) * snd T B) = (fst T B ≫ (x * y)) * snd T B
    rw [MonObj.comp_mul, k₂, ← Category.assoc, k₁, MonObj.comp_mul, _root_.mul_assoc]
    rfl
  refine ((inK_iff_locGen x).1 hx).baseChange τ.left (𝟙 _)
    ((congrArg (fun q => q.left) k₁).trans (Category.comp_id _).symm) fun k => ?_
  fin_cases k
  exacts [congrArg (fun q => q.left) k₃, congrArg (fun q => q.left) k₂]
theorem InK.inv (hL : L.IsLB) {x : T ⟶ B} (hx : InK B L x) : InK B L x⁻¹ := by
  have triv : KerPow.LocGen L (K := Fin 0) (fst T B).left ![] ![] :=
    KerPow.locGen_of_trivial hL fun U _ h => by simp
  refine (inK_iff_locGen _).2 (triv.comb hL (hx.translate x⁻¹) fun U _ h => ?_)
  rw [mul_inv_cancel, KerPow.translPt_one]
  simp [Fin.prod_univ_two]
theorem InK.mul (hL : L.IsLB) {x y : T ⟶ B} (hx : InK B L x) (hy : InK B L y) : InK B L (x * y) := by
  have triv : KerPow.LocGen L (K := Fin 0) (fst T B).left ![] ![] :=
    KerPow.locGen_of_trivial hL fun U _ h => by simp
  have H := triv.comb hL ((inK_iff_locGen y).1 hy) (φ'' := ![(snd T B).left, (translPt B y).left]) (ε'' := ![1, -1])
    fun U _ h => by simp [Fin.prod_univ_two]
  refine (inK_iff_locGen _).2 ((hx.translate y).comb hL H fun U _ h => ?_)
  simp [Fin.prod_univ_two]
variable (B) in

def kSubgroup (hL : L.IsLB) (T : Over S) : Subgroup (T ⟶ B) where
  carrier := {x | InK B L x}
  one_mem' := inK_one hL T
  mul_mem' := fun hx hy => InK.mul hL hx hy
  inv_mem' := fun hx => InK.inv hL hx
theorem InK.eq_one (hK : KTriv B L) {x : T ⟶ B} (hx : InK B L x) : x = 1 :=
  KerPow.eq_one_of_locGen hK x ((inK_iff_locGen x).1 hx)
variable (B) in

theorem inK_triv (x : T ⟶ B) : InK B (Inh.trivLB B.left) x := by
  intro p
  refine ⟨⊤, trivial, ?_⟩
  refine gen_chartPull (chartPullPull _ _ _ rfl)
    (⟨fun _ => 1⟩ : LB.Gen (translDiff B (Inh.trivLB B.left) x)) ?_
  intro i j
  exact (map_one _).trans
    ((congrArg₂ (· * ·) (Inh.linComb_triv_g _ _ i j) (map_one _)).trans (_root_.one_mul _)).symm
example (T : Over S) : kSubgroup B (Inh.trivLB_isLB B.left) T = ⊤ :=
  eq_top_iff.2 fun x _ => inK_triv B x
example (P : PolAV S) (T : Over S) : kSubgroup P.A P.isLB T = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun _ hx => InK.eq_one P.ktriv hx
example (P : PolAV S) (x : T ⟶ P.A) (hx : x ≠ 1) : ¬ InK P.A P.L x := fun h => hx (h.eq_one P.ktriv)
end GlobalTheory.UU
end


