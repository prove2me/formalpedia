-- Prove2me | Definitions.hex_4c.hex_39.Def_WeilConjectures_PoincareDuality_FiniteEtalePush
-- name    : WeilConjectures_PoincareDuality_FiniteEtalePush
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T16:00:28.851335+00:00
-- url     : https://prove2.me/theorems/4c3913e4-8581-54dd-8c62-0f56aea02165
-- title:
--   Finite étale pushforward and duality
-- statement:
--   For finite étale $\pi:U'\to U$ with $\pi_!\cong\pi_*$: $\pi_*\dashv\pi^*$ (`pushAdj`), the trace $\pi_*\mathbb Q_\ell/\mathbb Z_\ell\to\mathbb Q_\ell/\mathbb Z_\ell$ (`epsQ`); for a finite $f$, the preimage of $U$ is the complement of the preimage of $Z$ (`phiOpen`), with the induced identifications of $j_!$, compactly supported cohomology and Ext groups.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Theorem 1.6 (3), p. 139 (PDF p. 155): for étale f the trace mapping is the canonical adjunction map. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a8.hex_19.Def_WeilConjectures_PoincareDuality_CurveTraceExtDual
import Definitions.hex_a6.hex_58.Def_WeilConjectures_PoincareDuality_RelDualityChase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite étale pushforward and duality -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

lemma shriek_pfl {A B : Scheme.{0}} (j : A ⟶ B) [Etale j] : PreservesFiniteLimits (shriek j) :=
  preservesFiniteLimits_of_natIso ((shriekShAdj j).leftAdjointUniq (shriekAdj j))

attribute [local instance] shriek_pfl

section Ext

variable (ℓ : ℕ) [Fact ℓ.Prime] {U U' : Scheme.{0}} (π : U' ⟶ U) [Etale π] [IsFinite π]

/-- Restriction along `π` is additive. Registered as an instance. -/
instance restr_additive : (restr π).Additive := Functor.additive_of_preserves_binary_products _

/-- For finite étale `π` with `π_! ≅ π_*`, the adjunction `π_* ⊣ π^*`. -/
def pushAdj (e : shriek π ≅ smallEtalePushforward π) : smallEtalePushforward π ⊣ restr π :=
  (shriekAdj π).ofNatIsoLeft e

/-- The restriction of `ℚ_ℓ/ℤ_ℓ` to `U'` is `ℚ_ℓ/ℤ_ℓ`. -/
def restrQIso : (restr π).obj (qSh ℓ U) ≅ qSh ℓ U' :=
  (restrIsoPullback π).app _ ≪≫ constIso π (qAb ℓ)

/-- The trace map `π_*(ℚ_ℓ/ℤ_ℓ) ⟶ ℚ_ℓ/ℤ_ℓ`. -/
def epsQ (e : shriek π ≅ smallEtalePushforward π) :
    (smallEtalePushforward π).obj (qSh ℓ U') ⟶ qSh ℓ U :=
  (smallEtalePushforward π).map (restrQIso ℓ π).inv ≫ (pushAdj π e).counit.app (qSh ℓ U)

end Ext

section Natural

open TraceFormula.Finiteness

variable {U Z X X'' : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
  [IsEmpty ↑(pullback j i)] (hcov : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range i)
  (f : X'' ⟶ X) [IsFinite f]

lemma shriekPushforwardMap_natural {N N' : SmallEtaleAbelianSheaf (pullback j f)} (g : N ⟶ N') :
    (shriek j).map ((smallEtalePushforward (fp j f)).map g) ≫ shriekPushforwardMap j f N' =
      shriekPushforwardMap j f N ≫ (smallEtalePushforward f).map ((shriek (jpp j f)).map g) := by
  simp only [shriekPushforwardMap]
  rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  have hu := (shriekAdj (jpp j f)).unit.naturality g
  have hr := (restrPushforwardIso j f).inv.naturality ((shriek (jpp j f)).map g)
  simp only [Functor.id_map, Functor.comp_map] at hu hr
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hu, Functor.map_comp_assoc, hr]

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

lemma range_snd_eq :
    Set.range (pullback.snd (jCompl i) f) = Set.range (jCompl (pullback.fst f i)) := by
  rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
  show f ⁻¹' (Set.range i)ᶜ = (Set.range (pullback.fst f i))ᶜ
  rw [Scheme.Pullback.range_fst, Set.preimage_compl]

/-- The preimage of `U` under `f` is the complement of the preimage of `Z`. -/
def phiOpen : pullback (jCompl i) f ≅ (openCompl (pullback.fst f i)).toScheme :=
  IsOpenImmersion.isoOfRangeEq (f := pullback.snd (jCompl i) f) (g := jCompl (pullback.fst f i))
    (range_snd_eq i f)

lemma phiOpen_fac : (phiOpen i f).hom ≫ jCompl (pullback.fst f i) = pullback.snd (jCompl i) f :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- Extension by zero along equal morphisms. -/
def shriekIsoOfEq' {S T : Scheme.{0}} {e e' : S ⟶ T} [Etale e] [Etale e'] (h : e = e') :
    shriek e ≅ shriek e' := by
  subst h; exact Iso.refl _

/-- Transport of sheaves along `phiOpen`. -/
abbrev Tφ : SmallEtaleAbelianSheaf (pullback (jCompl i) f) ⥤
    SmallEtaleAbelianSheaf (openCompl (pullback.fst f i)).toScheme :=
  smallEtalePullback (phiOpen i f).inv

/-- Extension by zero from the preimage of `U`, through `phiOpen`. -/
def sigmaOpen : shriek (pullback.snd (jCompl i) f) ≅ Tφ i f ⋙ shriek (jCompl (pullback.fst f i)) :=
  shriekIsoOfEq' (phiOpen_fac i f).symm ≪≫ shriekCompIso _ _ ≪≫
    Functor.isoWhiskerRight (TraceFormula.Additivity.shriekIsoOfIso (phiOpen i f)) _

/-- The corresponding identification of compactly supported cohomology. -/
def hcOpenEquiv (F : SmallEtaleAbelianSheaf (pullback (jCompl i) f)) (r : ℕ) :
    SmallEtaleCohomology X'' ((shriek (pullback.snd (jCompl i) f)).obj F) r ≃+
      SmallEtaleCohomology X'' ((shriek (jCompl (pullback.fst f i))).obj ((Tφ i f).obj F)) r :=
  hIso ((sigmaOpen i f).app F) r

/-- The adjunction between transport along `phiOpen` and its inverse. -/
def adjOpen : Tφ i f ⊣ smallEtalePullback (phiOpen i f).hom :=
  (TraceFormula.Additivity.pullbackEquivOfIso (phiOpen i f)).toAdjunction

lemma isIso_adjOpen_counit_app : IsIso ((adjOpen i f).counit.app (qSh ℓ (openCompl (pullback.fst f i)).toScheme)) := by
  unfold adjOpen
  rw [Equivalence.toAdjunction_counit]
  infer_instance

/-- Transport of Ext groups into `ℚ_ℓ/ℤ_ℓ` along `phiOpen`. -/
def extOpenHom (F : SmallEtaleAbelianSheaf (pullback (jCompl i) f)) (s : ℕ) :
    Ext F (qSh ℓ (pullback (jCompl i) f)) s →+
      Ext ((Tφ i f).obj F) (qSh ℓ (openCompl (pullback.fst f i)).toScheme) s :=
  (extAdj (adjOpen i f) F _ s).comp
    ((Ext.mk₀ (constIso (phiOpen i f).hom (qAb ℓ)).inv).postcomp _ (add_zero s))

lemma extOpenHom_bijective (F : SmallEtaleAbelianSheaf (pullback (jCompl i) f)) (s : ℕ) :
    Function.Bijective (extOpenHom ℓ i f F s) :=
  (extAdj_bijective (adjOpen i f) F _ s).comp
    (postcomp_iso_bijective _ (constIso (phiOpen i f).hom (qAb ℓ)).symm s)

/-- `extOpenHom` as an isomorphism. -/
def extOpenEquiv (F : SmallEtaleAbelianSheaf (pullback (jCompl i) f)) (s : ℕ) :
    Ext F (qSh ℓ (pullback (jCompl i) f)) s ≃+
      Ext ((Tφ i f).obj F) (qSh ℓ (openCompl (pullback.fst f i)).toScheme) s :=
  AddEquiv.ofBijective _ (extOpenHom_bijective ℓ i f F s)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

end Open

section Step1

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X) [IsFinite f] [Etale (pullback.fst (jCompl i) f)]
  [IsFinite (pullback.fst (jCompl i) f)]
  (e : shriek (pullback.fst (jCompl i) f) ≅ smallEtalePushforward (pullback.fst (jCompl i) f))

/-- The comparison of `ℚ_ℓ/ℤ_ℓ` along `phiOpen` is an isomorphism. Registered as an instance. -/
instance isIso_muE : IsIso ((Tφ i f).map (constIso (phiOpen i f).hom (qAb ℓ)).inv ≫
      (adjOpen i f).counit.app (qSh ℓ (openCompl (pullback.fst f i)).toScheme)) := by
  have : IsIso ((adjOpen i f).counit.app (qSh ℓ (openCompl (pullback.fst f i)).toScheme)) :=
    isIso_adjOpen_counit_app ℓ i f
  infer_instance

end Step1

end WeilConjectures.PoincareDuality.FinPush


