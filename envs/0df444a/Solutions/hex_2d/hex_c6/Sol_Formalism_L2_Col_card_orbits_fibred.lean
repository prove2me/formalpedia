-- Prove2me | solution 1 for Formalism.L2.Col.card_orbits_fibred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:49:39.888518+00:00
-- url     : https://prove2.me/submissions/91f9618a-cf86-4b5d-8ebd-59f551610e69

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_df.hex_fe.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_OneAddInvPowLeExpOne
import Definitions.hex_cf.hex_07.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FactorialProductRearrangement
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Theorems.hex_5c.hex_ed.Thm_Formalism_L2_Col_card_orbits_free

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {A H D D₀ : Type} [Group A] [Group H] [MulAction (A × H) D] [MulAction A D₀]
namespace Formalism.L2.Col
theorem _root_.solution (pr : D → D₀) (hpr : ∀ (g : A × H) (d : D), pr (g • d) = g.1 • pr d)
    [Finite (MulAction.orbitRel.Quotient A D₀)] [Finite H] (hstab : ∀ x : D₀, Finite (MulAction.stabilizer A x))
    (hfree : ∀ (g : A × H) (d : D), g • d = d → g = 1) (F : ℕ)
    (hfin : ∀ x : D₀, Finite {d : D // pr d = x}) (hF : ∀ x : D₀, Nat.card {d : D // pr d = x} = F)
    (rep : MulAction.orbitRel.Quotient A D₀ → D₀)
    (hrep : ∀ c, (Quotient.mk'' (rep c) : MulAction.orbitRel.Quotient A D₀) = c) :
    (Nat.card (MulAction.orbitRel.Quotient (A × H) D) : ℝ) =
      (∑ᶠ c : MulAction.orbitRel.Quotient A D₀, ((Nat.card (MulAction.stabilizer A (rep c)) : ℕ) : ℝ)⁻¹) *
        ((F : ℝ) / (Nat.card H : ℕ)) := by
  classical
  let _ : MulAction (A × H) D₀ := MulAction.compHom D₀ (MonoidHom.fst A H)
  have hsm : ∀ (g : A × H) (x : D₀), g • x = g.1 • x := fun _ _ => rfl
  let e : MulAction.orbitRel.Quotient (A × H) D₀ ≃ MulAction.orbitRel.Quotient A D₀ :=
    Quotient.congrRight (r := MulAction.orbitRel (A × H) D₀) (r' := MulAction.orbitRel A D₀) (by
      intro a b
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨g.1, hg⟩
      · rintro ⟨g, hg⟩
        exact ⟨(g, 1), hg⟩)
  have he : ∀ x : D₀, e (Quotient.mk'' x) = Quotient.mk'' x := fun _ => rfl
  have hfinq : Finite (MulAction.orbitRel.Quotient (A × H) D₀) := Finite.of_equiv _ e.symm
  let _ : Fintype (MulAction.orbitRel.Quotient (A × H) D₀) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient A D₀) := Fintype.ofFinite _
  have hrep' : ∀ c : MulAction.orbitRel.Quotient (A × H) D₀,
      (Quotient.mk'' (rep (e c)) : MulAction.orbitRel.Quotient (A × H) D₀) = c := by
    intro c
    apply e.injective
    rw [he, hrep]
  have hst : ∀ x : D₀, Nat.card (MulAction.stabilizer (A × H) x) = Nat.card (MulAction.stabilizer A x) * Nat.card H := by
    intro x
    rw [← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun g => (⟨g.1.1, g.2⟩, g.1.2)
        invFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hstf : ∀ x : D₀, Finite (MulAction.stabilizer (A × H) x) := by
    intro x
    have := hstab x
    refine Nat.finite_of_card_ne_zero ?_
    rw [hst]
    exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  have hfc : ∀ x : D₀, Nat.card (fibre pr hpr x) = F := fun x => hF x
  have hff : ∀ x : D₀, Finite (fibre pr hpr x) := fun x => hfin x
  have hone : ∀ c : MulAction.orbitRel.Quotient (A × H) D₀,
      (Nat.card (MulAction.orbitRel.Quotient (MulAction.stabilizer (A × H) (rep (e c))) (fibre pr hpr (rep (e c)))) : ℝ) =
        ((Nat.card (MulAction.stabilizer A (rep (e c))) : ℕ) : ℝ)⁻¹ * ((F : ℝ) / (Nat.card H : ℕ)) := by
    intro c
    have := hstf (rep (e c))
    have := hff (rep (e c))
    rw [card_orbits_free _ _ ?_, hst, hfc]
    · push_cast
      rw [mul_inv, div_eq_mul_inv]
      ring
    · intro y
      rw [eq_bot_iff]
      intro γ hγ
      have h1 : (γ : A × H) • (y : D) = (y : D) := congrArg Subtype.val hγ
      exact Subtype.ext (hfree _ _ h1)
  have hfo : ∀ c : MulAction.orbitRel.Quotient (A × H) D₀,
      Finite (MulAction.orbitRel.Quotient (MulAction.stabilizer (A × H) (rep (e c))) (fibre pr hpr (rep (e c)))) := by
    intro c
    have := hff (rep (e c))
    exact Quotient.finite _
  rw [← Nat.card_congr (orbitsFib pr hpr (fun c => rep (e c)) hrep'), Nat.card_sigma, Nat.cast_sum,
    Finset.sum_congr rfl (fun c _ => hone c), ← Finset.sum_mul, finsum_eq_sum_of_fintype]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)
end Formalism.L2.Col
