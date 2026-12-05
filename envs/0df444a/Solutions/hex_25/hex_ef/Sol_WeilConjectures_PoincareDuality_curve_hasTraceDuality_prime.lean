-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.curve_hasTraceDuality_prime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:06:16.414674+00:00
-- url     : https://prove2.me/submissions/0dfae9fe-6b0f-4f62-b08d-a14cd073cb44

import Mathlib
import Definitions.hex_4c.hex_39.Def_WeilConjectures_PoincareDuality_FiniteEtalePush
import Definitions.hex_82.hex_f3.Def_WeilConjectures_CurveTrace_LccTrivializationHeavy
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
import Definitions.hex_d8.hex_dc.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy2
import Definitions.hex_d4.hex_f7.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy3
import Theorems.hex_fe.hex_87.Thm_WeilConjectures_Etale_CurveCd_hc_vanishing_field_curve_ell_prime
import Theorems.hex_30.hex_e2.Thm_WeilConjectures_Etale_RfShriek_subsingleton_H_shriek_of_ell
import Theorems.hex_34.hex_a3.Thm_WeilConjectures_CurveTrace_TrivializingCover_nsmul_id_coeff
import Theorems.hex_8d.hex_88.Thm_WeilConjectures_PoincareDuality_curve_trace
import Theorems.hex_5a.hex_fb.Thm_WeilConjectures_PoincareDuality_traceDuality_of_goodEpis
import Theorems.hex_09.hex_a1.Thm_WeilConjectures_PoincareDuality_traceDuality_pushforward_const

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.curve_hasTraceDuality_prime`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale WeilConjectures.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

section Absolute

variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [IsProper g]

include g in

theorem hc_vanishing_field_curve_of_ell' (d : ℕ) (hd1 : d ≤ 1) (hd : topologicalKrullDim U ≤ d)
    (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0) (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by
  obtain ⟨N, hN⟩ := hN
  exact RfShriek.subsingleton_H_shriek_of_ell j ℓ d
    (fun G hG hℓG r hr ↦ WeilConjectures.Etale.CurveCd.hc_vanishing_field_curve_ell_prime j g d hd1 hd ℓ hℓ G hG hℓG r hr)
    N F hF hN r hr

end Absolute

end WeilConjectures.Etale.CurveCd
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

variable {U P S : Scheme.{u}}
  (j : U ⟶ P)
  [IsOpenImmersion j]

theorem hc_vanishing_field_curve {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [IsProper g] (d : ℕ) (hd1 : d ≤ 1)
    (hd : topologicalKrullDim U ≤ d) (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0)
    (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) :=
  CurveCd.hc_vanishing_field_curve_of_ell' j g d hd1 hd ℓ hℓ F hF hN r hr

end WeilConjectures.Etale.RfShriek
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma nsmul_id_kernel_eq_zero {X : Scheme.{0}} {M F : SmallEtaleAbelianSheaf X} (p : M ⟶ F)
    (n : ℕ) (hM : n • 𝟙 M = 0) : n • 𝟙 (kernel p) = 0 := by
  have e : n • kernel.ι p = kernel.ι p ≫ (n • 𝟙 M) := by
    rw [Preadditive.comp_nsmul, Category.comp_id]
  rw [← cancel_mono (kernel.ι p), Preadditive.nsmul_comp, Category.id_comp, zero_comp, e, hM,
    comp_zero]

section Dual

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

lemma traceDuality_iff (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) :
    TraceDuality ℓ i d Tr F ↔
      ∀ r s (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr F r s h) := Iff.rfl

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

theorem preconnectedSpace_openCompl : PreconnectedSpace (openCompl i).toScheme := by
  have h : IsPreirreducible ((openCompl i : Cb.Opens) : Set Cb) :=
    (IrreducibleSpace.isIrreducible_univ Cb).isPreirreducible.open_subset (openCompl i).isOpen
      (Set.subset_univ _)
  have : PreconnectedSpace ((openCompl i : Cb.Opens) : Set Cb) :=
    Subtype.preconnectedSpace h.isPreconnected
  exact this

end WeilConjectures.PoincareDuality.CurveDu
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Steps

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

attribute [local instance] WeilConjectures.PoincareDuality.hasFiniteBiproducts_sheafGen

variable {K : Type} [Field K] [IsAlgClosed K] (g : Xb ⟶ Spec (.of K)) [IsProper g]

include g in

theorem hc_vanishing_curve (hℓ : (ℓ : K) ≠ 0) (d : ℕ) (hd1 : d ≤ 1)
    [SmoothOfRelativeDimension d (jCompl i ≫ g)]
    (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r) :=
  RfShriek.hc_vanishing_field_curve (jCompl i) g d hd1
    (TraceFormula.NoetherProj.topologicalKrullDim_le_of_smooth (jCompl i ≫ g) d) ℓ hℓ F hF hN r hr

end Steps

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Dual

lemma dualAt_of_isZero {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    {F : SmallEtaleAbelianSheaf (openCompl i).toScheme} (hF : IsZero F) (s : ℕ) :
    ∀ r (h : r + s = 2 * d), Function.Bijective (dualMap ℓ i d Tr F r s h) := by
  have hS : IsZero ((shriek (jCompl i)).obj F) := (shriek (jCompl i)).map_isZero hF
  intro r h
  have h1 : ∀ y : Ext F (qSh ℓ (openCompl i).toScheme) s, y = 0 := fun y => by
    rw [← Ext.mk₀_id_comp y, hF.eq_of_src (𝟙 F) 0, Ext.mk₀_zero, Ext.zero_comp]
  have h2 : ∀ x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r, x = 0 := fun x => by
    rw [← Ext.comp_mk₀_id x, hS.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.comp_zero]
  refine ⟨fun a b _ => (h1 a).trans (h1 b).symm, fun β => ⟨0, ?_⟩⟩
  ext x
  rw [h2 x, map_zero, map_zero]

lemma traceDuality_of_isZero {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    {F : SmallEtaleAbelianSheaf (openCompl i).toScheme} (hF : IsZero F) :
    TraceDuality ℓ i d Tr F :=
  (traceDuality_iff ℓ i d Tr F).2 fun r s h => dualAt_of_isZero ℓ i d Tr hF s r h

end Dual

section Curve

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

end Curve

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Curve

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

include c in

theorem curve_goodEpi (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) (hF : IsFiniteLocallyConstant F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) :
    ∃ (M : SmallEtaleAbelianSheaf (openCompl i).toScheme) (p : M ⟶ F), Epi p ∧
      TraceDuality ℓ i 1 Tr.toAddMonoidHom M ∧
        (IsFiniteLocallyConstant (kernel p) ∧ ∃ N : ℕ, (ℓ ^ N) • 𝟙 (kernel p) = 0) := by
  obtain ⟨N, hN⟩ := hN
  by_cases hU : Nonempty (openCompl i).toScheme
  · haveI : IsLocallyNoetherian Cb := LocallyOfFiniteType.isLocallyNoetherian (f := c)
    haveI : CompactSpace Cb := QuasiCompact.compactSpace_of_compactSpace c
    haveI : CompactSpace (openCompl i).toScheme :=
      QuasiCompact.compactSpace_of_compactSpace (jCompl i)
    haveI : AlgebraicGeometry.IsNoetherian (openCompl i).toScheme := ⟨⟩
    haveI : PreconnectedSpace (openCompl i).toScheme := CurveDu.preconnectedSpace_openCompl i
    haveI : ConnectedSpace (openCompl i).toScheme := { toNonempty := hU }
    obtain ⟨t⟩ := CurveTrace.TrivializingCover.of_lcc hF
    haveI := t.finite
    haveI := t.etale
    haveI := t.connected
    haveI := t.finiteM
    haveI := t.surjective
    have : (restr t.π).Additive := Functor.additive_of_preserves_binary_products _
    have hM : (ℓ ^ N) • 𝟙 ((smallEtalePushforward t.π).obj ((restr t.π).obj F)) = 0 := by
      rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id, ← Functor.map_nsmul,
        ← Functor.map_nsmul, hN, CategoryTheory.Functor.map_zero,
        CategoryTheory.Functor.map_zero]
    refine ⟨_, TraceFormula.Finiteness.trace t.π F, TraceFormula.Finiteness.epi_trace t.π t.surjective F,
      traceDuality_pushforward_const ℓ c i hℓ Tr t.π _ t.M
        ((restrIsoPullback t.π).app F ≪≫ t.iso) (t.nsmul_id_coeff hN),
      isFiniteLocallyConstant_kernel _
        (isFiniteLocallyConstant_pushforward_finiteEtale t.π (isFiniteLocallyConstant_restr t.π hF))
        hF, N, nsmul_id_kernel_eq_zero _ _ hM⟩
  · haveI : IsEmpty (openCompl i).toScheme := not_nonempty_iff.1 hU
    have hZ : IsZero F := ShriekFin.isZero_of_isEmpty_scheme F
    exact ⟨F, 𝟙 F, inferInstance, traceDuality_of_isZero ℓ i 1 _ hZ,
      isFiniteLocallyConstant_kernel _ hF hF, N, nsmul_id_kernel_eq_zero _ _ hN⟩

include c in

theorem curve_traceDuality_lcc (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) (hF : IsFiniteLocallyConstant F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) :
    TraceDuality ℓ i 1 Tr.toAddMonoidHom F := by
  have hsm : SmoothOfRelativeDimension (0 + 1) (jCompl i ≫ c) := inferInstance
  rw [Nat.zero_add] at hsm
  refine traceDuality_of_goodEpis ℓ i 1 Tr.toAddMonoidHom
    (fun G ↦ IsFiniteLocallyConstant G ∧ ∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0)
    (fun G hG ↦ curve_goodEpi ℓ c i hℓ Tr G hG.1 hG.2) (fun G hG ↦ ?_) F ⟨hF, hN⟩
  exact hc_vanishing_curve ℓ i c hℓ 1 le_rfl G (isConstructibleTorsion_of_isFiniteLocallyConstant hG.1) hG.2
    (2 * 1 + 1) (by omega)

end Curve

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

include c in

theorem curve_hasTraceDuality (hℓ : (ℓ : K) ≠ 0) :
    ∃ Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
        ≃+ QlZl ℓ,
      ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsFiniteLocallyConstant F →
        (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) → TraceDuality ℓ i 1 Tr.toAddMonoidHom F := by

  obtain ⟨⟨Tr⟩, -⟩ := curve_trace ℓ c i hℓ
  exact ⟨Tr, fun F hF hN ↦ curve_traceDuality_lcc ℓ c i hℓ Tr F hF hN⟩

include c in

/-- Poincaré duality for curves -/
theorem _root_.solution (hℓ : (ℓ : K) ≠ 0) : HasTraceDuality ℓ i 1 := by
  obtain ⟨Tr, h⟩ := curve_hasTraceDuality ℓ c i hℓ
  exact ⟨Tr.toAddMonoidHom, h⟩

end WeilConjectures.PoincareDuality
end

end
