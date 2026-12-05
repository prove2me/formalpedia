-- Prove2me | solution 1 for WeilConjectures.Etale.baseTraces_glue
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:44.542849+00:00
-- url     : https://prove2.me/submissions/b57ddb0b-1837-4228-9c17-db04df0bd4f1

import Mathlib
import Theorems.hex_d9.hex_4d.Thm_WeilConjectures_Etale_baseTrace_coherent
import Theorems.hex_26.hex_35.Thm_WeilConjectures_Etale_baseTrace_glue_at
import Theorems.hex_ee.hex_43.Thm_WeilConjectures_Etale_genArrow_comp
import Theorems.hex_e7.hex_f0.Thm_WeilConjectures_Etale_genArrow_const_map
import Theorems.hex_3a.hex_22.Thm_WeilConjectures_Etale_genTransition_eq_genArrow

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.baseTraces_glue`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
open WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.TraceFormula.Assembly (iotaLam mulEll mulEll_intCast)

namespace WeilConjectures.Etale

private theorem b_iota_one (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) :
    (iotaLam.{0} ℓ ν : zmodAb.{0} (ℓ ^ (ν + 1)) ⟶ zmodAb.{0} (ℓ ^ (ν + 1 + 1))) (ULift.up 1) =
      (ℓ : ℤ) • ULift.up 1 := by
  apply ULift.ext
  change mulEll ℓ ν (1 : ZMod (ℓ ^ (ν + 1))) = _
  rw [← Int.cast_one, mulEll_intCast]
  change (ℓ : ZMod (ℓ ^ (ν + 1 + 1))) * ((1 : ℤ) : ZMod _) = (ℓ : ℤ) • (1 : ZMod (ℓ ^ (ν + 1 + 1)))
  rw [zsmul_eq_mul, Int.cast_one, mul_one, mul_one, Int.cast_natCast]

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
  {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
  (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K p) (d : ℕ) [SmoothOfRelativeDimension d (j ≫ p)]

include hℓ hproj in
set_option backward.isDefEq.respectTransparency.types false in

/-- Gluing base traces given on a covering class of open immersions -/
theorem _root_.solution (B : ∀ ⦃W : Scheme.{0}⦄, (W ⟶ U) → Prop)
    (T : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι], B ι → ∀ ν : ℕ,
      (compactH j (2 * d)).obj ((shriek ι).obj (const W (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν)
    (hBs : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) (b : W' ⟶ W) [IsOpenImmersion ι] [IsOpenImmersion b],
      B ι → B (b ≫ ι))
    (hT : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : B ι) (b : W' ⟶ W) [IsOpenImmersion b]
      (ν : ℕ), (compactH j (2 * d)).map (genTransition ι b (Lam.{0} ℓ ν)) ≫ T ι hι ν = T (b ≫ ι) (hBs ι b hι) ν)
    (hTl : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : B ι) (ν : ℕ),
      (compactH j (2 * d)).map ((shriek ι).map ((Const W).map (iotaLam.{0} ℓ ν))) ≫ T ι hι (ν + 1) =
        T ι hι ν ≫ iotaLam.{0} ℓ ν)
    (hBc : ∀ x : U, ∃ (W : Scheme.{0}) (ι : W ⟶ U), IsOpenImmersion ι ∧ B ι ∧ x ∈ Set.range ι.base) :
    ∃ tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
        (compactH j (2 * d)).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν,
      (∀ {W V : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b] (ν : ℕ),
        (compactH j (2 * d)).map (genTransition a b (Lam.{0} ℓ ν)) ≫ tr a ν = tr (b ≫ a) ν) ∧
      (∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
        (compactH j (2 * d)).map ((shriek a).map ((Const V).map (iotaLam.{0} ℓ ν))) ≫ tr a (ν + 1) =
          tr a ν ≫ iotaLam.{0} ℓ ν) ∧
      (∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : B ι) (ν : ℕ), tr ι ν = T ι hι ν) := by
  let H := compactH j (2 * d)

  have hT' : ∀ (ν : ℕ) ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : B ι) (b : W' ⟶ W)
      [IsOpenImmersion b], H.map (genArrow (genTransitionSiteArrow ι b) (ℓ ^ (ν + 1))) ≫ T ι hι ν =
        T (b ≫ ι) (hBs ι b hι) ν := by
    intro ν W W' ι _ hι b _
    rw [← genTransition_eq_genArrow]
    exact hT ι hι b ν
  have G := fun (ν : ℕ) (V : U.Etale) =>
    baseTrace_glue_at ℓ hℓ j p hproj d ν B (fun _ ι _ hι => T ι hι ν) hBs (hT' ν) hBc V
  have Gl := fun (ν : ℕ) (V : U.Etale) =>
    baseTrace_glue_at ℓ hℓ j p hproj d ν B (fun _ ι _ hι => T ι hι ν ≫ iotaLam.{0} ℓ ν) hBs
      (fun W W' ι _ hι b _ => by rw [← Category.assoc, hT' ν ι hι b]) hBc V
  have hcoh := fun ν : ℕ => baseTrace_coherent H (ℓ ^ (ν + 1)) B (fun _ ι _ hι => T ι hι ν) hBs (hT' ν)
  refine ⟨fun {V} a _ ν => (G ν (Scheme.Etale.mk a)).choose, ?_, ?_, ?_⟩
  ·
    intro W V a _ b _ ν
    refine (G ν (Scheme.Etale.mk (b ≫ a))).unique (fun Q W₀ ι _ hι f g => ?_)
      (G ν (Scheme.Etale.mk (b ≫ a))).choose_spec.1
    have e1 := (G ν (Scheme.Etale.mk a)).choose_spec.1 Q ι hι (f ≫ genTransitionSiteArrow a b) g
    rw [genArrow_comp, H.map_comp, Category.assoc, ← genTransition_eq_genArrow] at e1
    exact e1
  ·
    intro V a _ ν
    let τ' := (G (ν + 1) (Scheme.Etale.mk a)).choose
    refine (Gl ν (Scheme.Etale.mk a)).unique (fun Q W₀ ι _ hι f g => ?_) (fun Q W₀ ι _ hι f g => ?_)
    · have e2 : genArrow f (ℓ ^ (ν + 1)) ≫ (shriek a).map ((Const V).map (iotaLam.{0} ℓ ν)) =
          (shriek Q.hom).map ((Const Q.left).map (iotaLam.{0} ℓ ν)) ≫ genArrow f (ℓ ^ (ν + 1 + 1)) :=
        genArrow_const_map f _ (ℓ : ℤ) (b_iota_one ℓ ν)
      have e3 : H.map (genArrow f (ℓ ^ (ν + 1 + 1))) ≫ τ' =
          H.map (genArrow g (ℓ ^ (ν + 1 + 1))) ≫ T ι hι (ν + 1) :=
        (G (ν + 1) (Scheme.Etale.mk a)).choose_spec.1 Q ι hι f g
      have e4 : genArrow g (ℓ ^ (ν + 1)) ≫ (shriek ι).map ((Const W₀).map (iotaLam.{0} ℓ ν)) =
          (shriek Q.hom).map ((Const Q.left).map (iotaLam.{0} ℓ ν)) ≫ genArrow g (ℓ ^ (ν + 1 + 1)) :=
        genArrow_const_map g _ (ℓ : ℤ) (b_iota_one ℓ ν)
      have e5 := hTl ι hι ν
      show H.map (genArrow f (ℓ ^ (ν + 1))) ≫ H.map ((shriek a).map ((Const V).map (iotaLam.{0} ℓ ν))) ≫ τ' =
        H.map (genArrow g (ℓ ^ (ν + 1))) ≫ T ι hι ν ≫ iotaLam.{0} ℓ ν
      exact (H.map_comp_assoc _ _ _).symm.trans ((congrArg (fun m => H.map m ≫ τ') e2).trans
        ((H.map_comp_assoc _ _ _).trans ((congrArg (H.map _ ≫ ·) e3).trans
        ((H.map_comp_assoc _ _ _).symm.trans ((congrArg (fun m => H.map m ≫ T ι hι (ν + 1)) e4.symm).trans
        ((H.map_comp_assoc _ _ _).trans (congrArg (H.map _ ≫ ·) e5)))))))
    · change H.map (genArrow f (ℓ ^ (ν + 1))) ≫ (G ν (Scheme.Etale.mk a)).choose ≫ iotaLam.{0} ℓ ν = _
      rw [← Category.assoc, (G ν (Scheme.Etale.mk a)).choose_spec.1 Q ι hι f g, Category.assoc]
  ·
    intro W ι _ hι ν
    refine ((G ν (Scheme.Etale.mk ι)).unique (G ν (Scheme.Etale.mk ι)).choose_spec.1
      (fun Q W₀ ι' _ hι' f g => ?_))
    exact hcoh ν Q ι hι ι' hι' f g

end WeilConjectures.Etale
end

end
