-- Prove2me | Definitions.hex_68.hex_81.Def_WeilConjectures_TraceFormula_FinitenessDevissageMain
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:10:14.61002+00:00
-- url     : https://prove2.me/theorems/688187e0-f7e3-5332-8a46-dbe38de3bd00
-- title:
--   Dévissage data for the generic constancy of higher direct images
-- statement:
--   - `TrivData i0 n L` (structure): a finite étale surjective $p:U'\to\mathbb P^1_A\setminus D_0$ with $U'$ integral and an isomorphism of $p^*L$ with a constant sheaf of finite value killed by $n$.
--   - `RG`, `RqS`: the sheaves $g^*R^qf_*G$ and $R^q\pi_*(j_!L)$; `DescLcc i0 n m`: for all such $L$ there is $a\ne0$ with $R^q\pi_*(j_!L)$ finite locally constant over $D(a)$ for all $q\ge m$.
--   - Five-lemma type statements for specialization maps and finiteness along long exact sequences (`sp_surjective_LES`, `sp_injective_LES`, `finiteStalks_LES`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7c.hex_ca.Def_WeilConjectures_TraceFormula_FinitenessCoverIsom
import Definitions.hex_67.hex_0b.Def_WeilConjectures_TraceFormula_FinitenessDevissageBase
import Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Dévissage data for the generic constancy of higher direct images -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek WeilConjectures.HigherDirectImage.Sp

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  (n : ℕ)

/-- A connected finite étale cover of `ℙ¹_A \ D₀` trivializing `L`, with finite `n`-torsion value. -/
structure TrivData (L : SmallEtaleAbelianSheaf (openCompl i0).toScheme) where
  U' : Scheme.{0}
  p : U' ⟶ (openCompl i0).toScheme
  [finite : IsFinite p]
  [etale : AlgebraicGeometry.Etale p]
  [integral : AlgebraicGeometry.IsIntegral U']
  surj : Surjective p
  M : Ab.{1}
  [fin : Finite (ToType M)]
  kill : ∀ m : ToType M, n • m = 0
  e : (restr p).obj L ≅ const U' M

attribute [instance] TrivData.finite TrivData.etale TrivData.integral TrivData.fin

lemma nsmul_eq_zero_of_const {X : Scheme.{0}} [Nonempty X] {M : Ab.{1}}
    (h : n • 𝟙 (const X M) = 0) (m : ToType M) : n • m = 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let s := geomPt X x
  have hinj := (bijective_constGerm s M).1
  apply hinj
  rw [map_nsmul, map_zero]
  have h2 : ((Scheme.pointSmallEtale s).sheafFiber.map (n • 𝟙 (const X M))).hom = 0 := by
    rw [h, Functor.map_zero]; rfl
  have h3 := congrArg (fun φ ↦ φ (constGerm s M m)) h2
  have : ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).Additive :=
    Functor.additive_of_preserves_binary_products _
  have h4 : (Scheme.pointSmallEtale s).sheafFiber.map (n • 𝟙 (const X M)) =
      n • 𝟙 ((Scheme.pointSmallEtale s).sheafFiber.obj (const X M)) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have h5 : (n • 𝟙 ((Scheme.pointSmallEtale s).sheafFiber.obj (const X M))).hom
      (constGerm s M m) = n • constGerm s M m := by simp
  rw [← h5, ← h4]
  exact h3

variable [IsDomain A] [IsIntegrallyClosed A]

omit [IsIntegrallyClosed A] in
lemma connectedSpace_U [IsNoetherianRing A] [Nonempty (openCompl i0).toScheme] :
    ConnectedSpace (openCompl i0).toScheme := by
  have : IrreducibleSpace (openCompl i0).toScheme :=
    (openCompl i0).ι.isOpenEmbedding.irreducibleSpace
  infer_instance

lemma lcc_away_dvd {F : SmallEtaleAbelianSheaf (Spec (.of A))} {a b : A}
    (h : IsFiniteLocallyConstant ((smallEtalePullback (ιAway b)).obj F)) (hb : b ∣ a) :
    IsFiniteLocallyConstant ((smallEtalePullback (ιAway a)).obj F) := by
  obtain ⟨c, rfl⟩ := hb
  exact lcc_away_mul h c

section LES

variable {Y X X' : Scheme.{0}} (f : Y ⟶ X) (g : X' ⟶ X)
  {S : ShortComplex (SmallEtaleAbelianSheaf Y)} (hS : S.ShortExact)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ X'} {t : Spec (.of Ω') ⟶ X'}
  (β : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s) (q : ℕ)

/-- The sheaf `g^* R^q f_* G`. -/
abbrev RG (q : ℕ) (G : SmallEtaleAbelianSheaf Y) : SmallEtaleAbelianSheaf X' :=
  (smallEtalePullback g).obj ((higherDirectImage f q).obj G)

include hS in

theorem sp_surjective_LES (hA : Function.Surjective (sp β (RG f g q S.X₂)))
    (hC : Function.Surjective (sp β (RG f g (q + 1) S.X₁)))
    (hD : Function.Injective (sp β (RG f g (q + 1) S.X₂))) :
    Function.Surjective (sp β (RG f g q S.X₃)) :=
  sp_surjective_four β ((sc₃ f hS q).map (smallEtalePullback g)).zero
    ((sc₁ f hS q).map (smallEtalePullback g)).zero ((exact₃ f hS q).map _)
    ((exact₁ f hS q).map _) hA hC hD

include hS in

theorem sp_injective_LES (hA : Function.Surjective (sp β (RG f g q S.X₁)))
    (hB : Function.Injective (sp β (RG f g q S.X₂)))
    (hD : Function.Injective (sp β (RG f g (q + 1) S.X₁))) :
    Function.Injective (sp β (RG f g q S.X₃)) :=
  sp_injective_four β ((S.map (higherDirectImage f q)).map (smallEtalePullback g)).zero
    ((sc₃ f hS q).map (smallEtalePullback g)).zero ((exact₂ f hS q).map _)
    ((exact₃ f hS q).map _) hA hB hD

include hS in

theorem finiteStalks_LES (hA : FiniteStalks (RG f g q S.X₂))
    (hC : FiniteStalks (RG f g (q + 1) S.X₁)) : FiniteStalks (RG f g q S.X₃) :=
  finiteStalks_of_exact ((sc₃ f hS q).map (smallEtalePullback g)).zero
    ((exact₃ f hS q).map _) hA hC

end LES

section Main

variable (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]
  [IsFinite (i0 ≫ P1.π A)] [AlgebraicGeometry.Etale (i0 ≫ P1.π A)] (hn : IsUnit (n : A))

/-- The sheaf `R^q π_* (j_! L)` on `Spec A`. -/
abbrev RqS (q : ℕ) (L : SmallEtaleAbelianSheaf (openCompl i0).toScheme) :
    SmallEtaleAbelianSheaf (Spec (.of A)) :=
  (higherDirectImage (P1.π A) q).obj ((shriek (jCompl i0)).obj L)

/-- Generic constancy from degree `m` on: some `D(a)`, `a ≠ 0`, over which all `R^q π_* (j_! L)`, `q ≥ m`, are finite locally constant. -/
def DescLcc (m : ℕ) : Prop :=
  ∀ L : SmallEtaleAbelianSheaf (openCompl i0).toScheme, IsFiniteLocallyConstant L →
    n • 𝟙 L = 0 → ∃ a : A, a ≠ 0 ∧ ∀ q, m ≤ q →
      IsFiniteLocallyConstant ((smallEtalePullback (ιAway a)).obj (RqS i0 q L))

end Main

end WeilConjectures.TraceFormula.Finiteness


