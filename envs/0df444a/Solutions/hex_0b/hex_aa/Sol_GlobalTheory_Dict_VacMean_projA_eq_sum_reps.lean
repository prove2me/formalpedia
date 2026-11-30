-- Prove2me | solution 1 for GlobalTheory.Dict.VacMean.projA_eq_sum_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:56:49.011132+00:00
-- url     : https://prove2.me/submissions/67eab56b-4d7b-4cb6-9878-f81947a2e4f6

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_59.hex_95.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ProjAEqSumReps
import Theorems.hex_f8.hex_53.Thm_GlobalTheory_SW_TensVac_Good_ip_eq_zero
import Theorems.hex_c2.hex_5b.Thm_GlobalTheory_SW_TensVac_Good_rho_rho
import Theorems.hex_b9.hex_66.Thm_GlobalTheory_SW_TensVac_rho_sb
import Theorems.hex_71.hex_25.Thm_GlobalTheory_SW_TensVac_rho_zero
import Theorems.hex_e5.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacMean
open GlobalTheory.SW.TensVac GlobalTheory.SW.TensLat
namespace GlobalTheory.Dict.VacMean
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}
    {X : Data E r} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
    (hs : IsSympl X bas) (hn : Even n) {w : E}
    {A A' : AddSubgroup (Matrix (Fin n) (Fin r) E)} (hA : Good X w A) (hA' : Good X w A')
    {v : TF n g} (hv : IsVac X bas w A' v) {R : Finset (Matrix (Fin n) (Fin r) E)}
    (hR : ∀ y ∈ R, y ∈ A) (hR' : ∀ y ∈ A, ∃! y' ∈ R, y - y' ∈ A') :
    projA X bas w A v = ((R.card : ℂ))⁻¹ • ∑ y ∈ R, epsW X w y • heisG X bas y v := by
  have hfix : ∀ y, epsW X w y • heisG X bas y v = v ↔ y ∈ A' := by
    refine fun y => ⟨fun h => ?_, hv.2.2 y⟩
    by_contra hy
    have := hA'.ip_eq_zero idx hs hn hv hy
    rw [h, hv.2.1] at this
    exact one_ne_zero this
  have hiff : ∀ a ∈ A, ∀ b ∈ A, epsW X w a • heisG X bas a v = epsW X w b • heisG X bas b v ↔
      b - a ∈ A' := by
    intro a ha b hb
    rw [← neg_add_eq_sub, ← hfix, ← hA.rho_rho idx hs hn (A.neg_mem ha) hb hv.1]
    constructor
    · intro h
      rw [← h, hA.rho_rho idx hs hn (A.neg_mem ha) ha hv.1, neg_add_cancel,
        rho_zero idx hs hn hv.1]
    · intro h
      conv_lhs => rw [← h]
      rw [hA.rho_rho idx hs hn ha (A.neg_mem ha) (rho_sb idx hs hn b hv.1), add_neg_cancel,
        rho_zero idx hs hn (rho_sb idx hs hn b hv.1)]
  have hinj : Set.InjOn (fun y => epsW X w y • heisG X bas y v) R := fun a ha b hb h =>
    (hR' b (hR b hb)).unique ⟨ha, (hiff a (hR a ha) b (hR b hb)).1 h⟩
      ⟨hb, by rw [sub_self]; exact A'.zero_mem⟩
  have himg : (fun y => epsW X w y • heisG X bas y v) '' A =
      (fun y => epsW X w y • heisG X bas y v) '' R := by
    refine Set.Subset.antisymm ?_ (Set.image_mono fun y hy => hR y hy)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y', ⟨h1, h2⟩, -⟩ := hR' y hy
    exact ⟨y', h1, (hiff y' (hR y' h1) y hy).2 h2⟩
  rw [projA, himg, finsum_mem_image hinj, finsum_mem_coe_finset, hinj.ncard_image,
    Set.ncard_coe_finset]
end GlobalTheory.Dict.VacMean
