-- Prove2me | solution 1 for GlobalTheory.FamRigid.finite_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:11:13.912522+00:00
-- url     : https://prove2.me/submissions/3edeb982-378b-4a67-9238-eba42eccec72

import Mathlib
import Definitions.hex_7d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUniqueStatement
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEqNsmulOfDvdPairing
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_40.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_InversionStatement
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_99.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UniformizationPeriodLatticeChange
import Theorems.hex_19.hex_77.Thm_GlobalTheory_FamRigid_imForm_apply
import Theorems.hex_25.hex_28.Thm_GlobalTheory_FamRigid_re_eq_imForm
import Theorems.hex_6c.hex_72.Thm_GlobalTheory_FamRigid_isBounded_sublevel
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix nonZeroDivisors
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi
open GlobalTheory GlobalTheory.FamRigid
namespace GlobalTheory.FamRigid
theorem _root_.solution {g : ℕ} {L : Type} [AddCommGroup L] [Module.Finite ℤ L] (P : L →+ (Fin g → ℂ))
    (hinj : Function.Injective P) (hd : DiscreteTopology P.range)
    (hsp : Submodule.span ℝ (Set.range P) = ⊤) (Hm : Matrix (Fin g) (Fin g) ℂ)
    (hp : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) (δ : L ≃ₗ[ℤ] L)
    (k : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (hk : ∀ a, P (δ a) = k (P a))
    (hiso : ∀ a b, (hermForm Hm (P (δ a)) (P (δ b))).im = (hermForm Hm (P a) (P b)).im) :
    ∃ n, 0 < n ∧ δ ^ n = 1 := by
  have hB : (imForm Hm).compl₁₂ (k.restrictScalars ℝ) (k.restrictScalars ℝ) = imForm Hm := by
    refine LinearMap.ext_on hsp ?_
    rintro _ ⟨a, rfl⟩
    refine LinearMap.ext_on hsp ?_
    rintro _ ⟨b, rfl⟩
    simp only [LinearMap.compl₁₂_apply, LinearMap.restrictScalars_apply, ← hk, imForm_apply, hiso]
  have hQ : ∀ a, (hermForm Hm (P (δ a)) (P (δ a))).re = (hermForm Hm (P a) (P a)).re := by
    intro a
    rw [re_eq_imForm, re_eq_imForm, hk, ← map_smul]
    conv_rhs => rw [← hB]
    rfl
  have hQn : ∀ (n : ℕ) a, (hermForm Hm (P ((δ ^ n) a)) (P ((δ ^ n) a))).re =
      (hermForm Hm (P a) (P a)).re := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; rw [pow_succ', LinearEquiv.mul_apply, hQ, ih]
  have hper : ∀ a, ∃ n, 0 < n ∧ (δ ^ n) a = a := by
    intro a
    have hfin := Metric.finite_isBounded_inter_isClosed (s := (P.range : Set (Fin g → ℂ)))
      DiscreteTopology.isDiscrete (isBounded_sublevel Hm hp (hermForm Hm (P a) (P a)).re)
      AddSubgroup.isClosed_of_discrete
    obtain ⟨m, n, hmn, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
      (f := fun n : ℕ => P ((δ ^ n) a)) (t := _ ∩ (P.range : Set (Fin g → ℂ))) (fun n => Set.mem_inter
        (show P ((δ ^ n) a) ∈ {z : Fin g → ℂ | (hermForm Hm z z).re ≤ (hermForm Hm (P a) (P a)).re}
          from (hQn n a).le) ⟨_, rfl⟩) hfin
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    refine ⟨d + 1, Nat.succ_pos _, ?_⟩
    have := hinj he
    rw [add_assoc, pow_add, LinearEquiv.mul_apply] at this
    exact ((δ ^ m).injective this).symm
  choose N hN hNa using hper
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := L)
  refine ⟨∏ a ∈ S, N a, Finset.prod_pos fun a _ => hN a, ?_⟩
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext_on hS ?_
  intro a ha
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem N (Finset.mem_coe.1 ha)
  rw [hd]
  change (δ ^ (N a * d)) a = a
  clear hd
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.mul_succ, pow_add, LinearEquiv.mul_apply, hNa, ih]
end GlobalTheory.FamRigid
