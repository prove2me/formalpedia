-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.CurveDu.degZeroDuality_const
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:10.579684+00:00
-- url     : https://prove2.me/submissions/70562777-4adf-447a-add6-f9fc87e9e911

import Mathlib
import Definitions.hex_5a.hex_0b.Def_WeilConjectures_PoincareDuality_CurveDualityAuxHeavy
import Definitions.hex_3d.hex_08.Def_WeilConjectures_PoincareDuality_CurveTraceAuxHeavy2
import Theorems.hex_0d.hex_91.Thm_WeilConjectures_Etale_exists_compatible_roots
import Theorems.hex_58.hex_7d.Thm_WeilConjectures_PoincareDuality_CurveDu_H_map_shriek_iotaQ_injective
import Theorems.hex_4c.hex_2e.Thm_WeilConjectures_PoincareDuality_CurveDu_bijective_of_gen
import Theorems.hex_61.hex_08.Thm_WeilConjectures_PoincareDuality_CurveDu_card_hom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.CurveDu.degZeroDuality_const`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Dual

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

lemma dualMap_apply_apply (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) (r s : ℕ)
    (h : r + s = 2 * d) (y : Ext F (qSh ℓ (openCompl i).toScheme) s)
    (x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r) :
    dualMap ℓ i d Tr F r s h y x = Tr (x.comp (y.mapExactFunctor (shriek (jCompl i))) h) := rfl

lemma degZero_iff (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) :
    DegZeroDuality ℓ i d Tr F ↔ Function.Bijective (dualMap ℓ i d Tr F (2 * d) 0 (add_zero _)) :=
  Iff.rfl

end Dual

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.CurveDu

open WeilConjectures.Etale WeilConjectures.PoincareDuality.ExtQ WeilConjectures.PoincareDuality.CurveTr

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

include c in

/-- Degree-zero duality for the constant sheaf $\mathbb Z/\ell^{\nu+1}$ on a connected curve -/
theorem _root_.solution (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    [PreconnectedSpace (openCompl i).toScheme] [Nonempty (openCompl i).toScheme] (ν : ℕ) :
    DegZeroDuality ℓ i 1 Tr.toAddMonoidHom (const (openCompl i).toScheme (Lam.{0} ℓ ν)) := by
  obtain ⟨ζ, hζ, hζℓ⟩ := exists_compatible_roots K hℓ
  rw [degZero_iff]
  let eB : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj
      (const (openCompl i).toScheme (Lam.{0} ℓ ν))) (2 * 1) ≃+ ZMod (ℓ ^ (ν + 1)) :=
    (eA c i (Lam.{0} ℓ ν)).trans (CurveTr.eH c hℓ hζ ν)
  let y₀ : Ext (const (openCompl i).toScheme (Lam.{0} ℓ ν)) (qSh ℓ (openCompl i).toScheme) 0 :=
    Ext.mk₀ (ιX ℓ (openCompl i).toScheme ν)
  have hφ : ∀ x, dualMap ℓ i 1 Tr.toAddMonoidHom _ (2 * 1) 0 (add_zero _) y₀ x =
      Tr (Sheaf.H.map ((shriek (jCompl i)).map (ιX ℓ (openCompl i).toScheme ν)) 2 x) := by
    intro x
    rw [dualMap_apply_apply, Ext.mapExactFunctor_mk₀]
    rfl
  have hinj := H_map_shriek_iotaQ_injective ℓ c i hℓ ν
  refine bijective_of_gen _ (ℓ ^ (ν + 1)) (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero) ?_
    (card_hom ℓ ν eB) y₀ ?_
  · rw [Nat.card_congr ((extQEquiv ℓ _ ν 0).trans
      (LocConstU.H0Equiv _ (Lam.{0} ℓ ν))).toEquiv,
      Nat.card_congr (lcEquiv (openCompl i).toScheme _)]
    change Nat.card (ULift.{1} (ZMod (ℓ ^ (ν + 1)))) = _
    rw [Nat.card_ulift, Nat.card_zmod]
  · intro k hk
    have hx : ∀ x : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj
        (const (openCompl i).toScheme (Lam.{0} ℓ ν))) (2 * 1), k • x = 0 := fun x ↦ by
      have h1 := congrArg (fun g ↦ g x) hk
      simp only [AddMonoidHom.coe_smul, Pi.smul_apply, AddMonoidHom.zero_apply] at h1
      rw [← map_zsmul, hφ] at h1
      exact hinj (((AddEquiv.map_eq_zero_iff Tr).1 h1).trans (map_zero _).symm)
    have h2 := congrArg eB (hx (eB.symm 1))
    rw [map_zsmul, AddEquiv.apply_symm_apply, map_zero, zsmul_eq_mul, mul_one] at h2
    exact (CharP.intCast_eq_zero_iff (ZMod (ℓ ^ (ν + 1))) (ℓ ^ (ν + 1)) k).1 h2

end WeilConjectures.PoincareDuality.CurveDu
end

end
