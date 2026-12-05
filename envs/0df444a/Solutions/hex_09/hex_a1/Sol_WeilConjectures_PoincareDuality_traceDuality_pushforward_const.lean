-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.traceDuality_pushforward_const
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:43:49.236471+00:00
-- url     : https://prove2.me/submissions/cdc522b0-a78d-4dc0-99f6-7a68d9200eb8

import Mathlib
import Theorems.hex_7c.hex_49.Thm_WeilConjectures_CurveTrace_CurveExtension_exists_finite_compactified_cover
import Theorems.hex_04.hex_20.Thm_WeilConjectures_PoincareDuality_FinPush_bijective_dualMap_step1
import Theorems.hex_ec.hex_dd.Thm_WeilConjectures_PoincareDuality_dualAt_const_of_lam
import Theorems.hex_89.hex_91.Thm_WeilConjectures_PoincareDuality_dualAt_of_iso
import Theorems.hex_1a.hex_fd.Thm_WeilConjectures_PoincareDuality_traceDuality_constLam_transported

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.traceDuality_pushforward_const`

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

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.PoincareDuality.FinPush.shriek_pfl

section Natural

open TraceFormula.Finiteness

variable {U Z X X'' : Scheme.{0}}
  (j : U ⟶ X)
  [IsOpenImmersion j]
  (i : Z ⟶ X)
  [IsEmpty ↑(pullback j i)]
  (f : X'' ⟶ X)
  [IsFinite f]

end Natural

section Cup

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X) [IsFinite f] [Etale (pullback.fst (jCompl i) f)]
  [IsFinite (pullback.fst (jCompl i) f)]
  (e : shriek (pullback.fst (jCompl i) f) ≅ smallEtalePushforward (pullback.fst (jCompl i) f))

end Cup

section Open

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X)

end Open

section Step1

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X) [IsFinite f] [Etale (pullback.fst (jCompl i) f)]
  [IsFinite (pullback.fst (jCompl i) f)]
  (e : shriek (pullback.fst (jCompl i) f) ≅ smallEtalePushforward (pullback.fst (jCompl i) f))

theorem traceDuality_step1 (d : ℕ)
    (Tr : SmallEtaleCohomology X ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    (F : SmallEtaleAbelianSheaf (pullback (jCompl i) f))
    (hF : TraceDuality ℓ (pullback.fst f i) d (trStep1 ℓ i f e (2 * d) Tr) ((Tφ i f).obj F)) :
    TraceDuality ℓ i d Tr ((smallEtalePushforward (pullback.fst (jCompl i) f)).obj F) := by
  rw [traceDuality_iff] at hF ⊢
  intro r s h
  exact bijective_dualMap_step1 ℓ i f e d Tr F r s h (hF r s h)

theorem traceDuality_step1' (d : ℕ)
    (Tr : SmallEtaleCohomology X ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    (F : SmallEtaleAbelianSheaf (pullback (jCompl i) f))
    (hF : TraceDuality ℓ (pullback.fst f i) d
      (trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _) (2 * d) Tr) ((Tφ i f).obj F)) :
    TraceDuality ℓ i d Tr ((smallEtalePushforward (pullback.fst (jCompl i) f)).obj F) :=
  traceDuality_step1 ℓ i f _ d Tr F hF

end Step1

end WeilConjectures.PoincareDuality.FinPush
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

lemma traceDuality_of_iso {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    {F G : SmallEtaleAbelianSheaf (openCompl i).toScheme} (e : F ≅ G)
    (hG : TraceDuality ℓ i d Tr G) : TraceDuality ℓ i d Tr F :=
  (traceDuality_iff ℓ i d Tr F).2 fun r s h =>
    dualAt_of_iso ℓ i d Tr e s (fun r h => (traceDuality_iff ℓ i d Tr G).1 hG r s h) r h

theorem traceDuality_const_of_lam {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    (d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    (hLam : ∀ ν, TraceDuality ℓ i d Tr (const (openCompl i).toScheme (Lam.{0} ℓ ν)))
    (A : Ab.{1}) [Finite (ToType A)] {N : ℕ} (hA : (ℓ ^ N) • 𝟙 A = 0) :
    TraceDuality ℓ i d Tr (const (openCompl i).toScheme A) :=
  (traceDuality_iff ℓ i d Tr _).2 fun r s h => dualAt_const_of_lam ℓ i d Tr s
    (fun ν r h => (traceDuality_iff ℓ i d Tr _).1 (hLam ν) r s h) A hA r h

end Dual

section Curve

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

include c in

theorem traceDuality_const_transported (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    {X'' : Scheme.{0}} [IsIntegral X''] (c'' : X'' ⟶ Spec (.of K)) [IsProper c'']
    [SmoothOfRelativeDimension 1 c''] (f : X'' ⟶ Cb) [IsFinite f] (hfc : f ≫ c = c'')
    [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]
    (G : SmallEtaleAbelianSheaf (pullback (jCompl i) f)) (A : Ab.{1}) [Finite (ToType A)]
    (e : G ≅ const (pullback (jCompl i) f) A) {N : ℕ} (hA : (ℓ ^ N) • 𝟙 A = 0) :
    TraceDuality ℓ (pullback.fst f i) 1
      (FinPush.trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _) (2 * 1) Tr.toAddMonoidHom)
      ((FinPush.Tφ i f).obj G) :=
  traceDuality_of_iso ℓ (pullback.fst f i) 1 _
    ((FinPush.Tφ i f).mapIso e ≪≫ constIso (FinPush.phiOpen i f).inv A)
    (traceDuality_const_of_lam ℓ (pullback.fst f i) 1 _
      (traceDuality_constLam_transported ℓ c i hℓ Tr c'' f hfc) A hA)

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

/-- Trace duality for pushforwards of constant sheaves -/
theorem _root_.solution (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    {U' : Scheme.{0}} (π : U' ⟶ (openCompl i).toScheme) [IsFinite π] [AlgebraicGeometry.Etale π]
    [Surjective π] [ConnectedSpace U'] (G : SmallEtaleAbelianSheaf U') (A : Ab.{1})
    [Finite (ToType A)] (e : G ≅ const U' A) {N : ℕ} (hA : (ℓ ^ N) • 𝟙 A = 0) :
    TraceDuality ℓ i 1 Tr.toAddMonoidHom ((smallEtalePushforward π).obj G) := by
  have hne : Nonempty U' := inferInstance
  haveI : Nonempty (openCompl i).toScheme := ⟨π (Classical.arbitrary U')⟩
  haveI : IsIntegral (openCompl i).toScheme := isIntegral_of_isOpenImmersion (jCompl i)
  have hsm' : SmoothOfRelativeDimension (0 + (0 + 1)) (π ≫ jCompl i ≫ c) := inferInstance
  have hsm : SmoothOfRelativeDimension 1 (π ≫ jCompl i ≫ c) := by
    rwa [Nat.zero_add, Nat.zero_add] at hsm'
  haveI : IsIntegral U' := CurveTrace.integral_of_connected_smooth_curve (π ≫ jCompl i ≫ c)
  obtain ⟨C'', d'', a, f, hC'', hd'', hs'', ha, -, hfc, haf, hf, -⟩ :=
    CurveTrace.CurveExtension.exists_finite_compactified_cover c (jCompl i) π
  letI := hC''
  letI := hd''
  letI := hs''
  letI := ha
  letI := hf
  let ψ : U' ⟶ pullback (jCompl i) f := pullback.lift π a haf.symm
  have hψa : ψ ≫ pullback.snd (jCompl i) f = a := pullback.lift_snd _ _ _
  have hψπ : ψ ≫ pullback.fst (jCompl i) f = π := pullback.lift_fst _ _ _
  have : IsOpenImmersion (ψ ≫ pullback.snd (jCompl i) f) := by rw [hψa]; infer_instance
  have hψo : IsOpenImmersion ψ := IsOpenImmersion.of_comp ψ (pullback.snd (jCompl i) f)
  have : IsProper (ψ ≫ pullback.fst (jCompl i) f) := by rw [hψπ]; infer_instance
  have hψp : IsProper ψ := IsProper.of_comp ψ (pullback.fst (jCompl i) f)

  have hpre : PreconnectedSpace ↑(pullback (jCompl i) f) := by
    have h1 : IsPreirreducible (Set.range (pullback.snd (jCompl i) f)) :=
      (IrreducibleSpace.isIrreducible_univ C'').isPreirreducible.open_subset
        (pullback.snd (jCompl i) f).isOpenEmbedding.isOpen_range (Set.subset_univ _)
    have h2 : _root_.IsPreconnected (Set.univ : Set ↑(pullback (jCompl i) f)) := by
      rw [← (pullback.snd (jCompl i) f).isOpenEmbedding.isInducing.isPreconnected_image,
        Set.image_univ]
      exact h1.isPreconnected
    exact ⟨h2⟩
  have hrange : Set.range ψ = Set.univ :=
    IsClopen.eq_univ ⟨ψ.isClosedMap.isClosed_range, ψ.isOpenEmbedding.isOpen_range⟩
      (Set.range_nonempty _)
  have hψi : IsIso ψ := (isIso_iff_isOpenImmersion_and_surjective ψ).2
    ⟨hψo, ⟨Set.range_eq_univ.1 hrange⟩⟩
  have hfst : pullback.fst (jCompl i) f = inv ψ ≫ π := by
    rw [IsIso.eq_inv_comp, hψπ]
  haveI : IsFinite (pullback.fst (jCompl i) f) := by rw [hfst]; infer_instance
  haveI : AlgebraicGeometry.Etale (pullback.fst (jCompl i) f) := by rw [hfst]; infer_instance
  let G₁ := (smallEtalePushforward ψ).obj G
  have eG : G₁ ≅ const (pullback (jCompl i) f) A :=
    (smallEtalePushforward ψ).mapIso e ≪≫
      (pushforwardCongr (IsIso.inv_inv (f := ψ)).symm).app _ ≪≫ constPushIso (inv ψ) A
  have E : (smallEtalePushforward π).obj G ≅
      (smallEtalePushforward (pullback.fst (jCompl i) f)).obj G₁ :=
    (pushforwardCongr hψπ.symm).app G ≪≫
      ((smallEtalePushforwardComp ψ (pullback.fst (jCompl i) f)).app G).symm
  have hd : (a ≫ d'') = π ≫ jCompl i ≫ c := by rw [← hfc, ← Category.assoc, haf, Category.assoc]
  exact traceDuality_of_iso ℓ i 1 _ E
    (FinPush.traceDuality_step1' ℓ i f 1 Tr.toAddMonoidHom G₁
      (traceDuality_const_transported ℓ c i hℓ Tr d'' f hfc G₁ A eG hA))

end Curve

end WeilConjectures.PoincareDuality
end

end
