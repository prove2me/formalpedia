-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Univ.perfectModelHyp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T18:19:11.479112+00:00
-- url     : https://prove2.me/submissions/ee0f7876-fdea-437e-a90a-b6992c384e05

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_f8.hex_87.Def_WeilConjectures_Etale_ClosedCohomology
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_ba.hex_44.Def_WeilConjectures_TraceFormula_CorollaryLamMain
import Definitions.hex_e9.hex_9c.Def_WeilConjectures_TraceFormula_CorollaryLamModel
import Definitions.hex_68.hex_dd.Def_WeilConjectures_TraceFormula_CorollaryMinimalExistHeavy1
import Definitions.hex_57.hex_46.Def_WeilConjectures_TraceFormula_CorollaryModEllMain
import Definitions.hex_7e.hex_a9.Def_WeilConjectures_TraceFormula_CorollaryModEllPN
import Definitions.hex_ba.hex_31.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjMain
import Definitions.hex_1b.hex_73.Def_WeilConjectures_TraceFormula_CorollaryPNCdMain
import Definitions.hex_ee.hex_48.Def_WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy4
import Definitions.hex_6a.hex_00.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy3
import Definitions.hex_58.hex_9f.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy1
import Definitions.hex_5e.hex_ac.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy2
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup
import Definitions.hex_96.hex_75.Def_WeilConjectures_TraceFormula_QuasiIsoModel
import Theorems.hex_6e.hex_6e.Thm_WeilConjectures_TraceFormula_Finiteness_genericSepFactorHyp
import Theorems.hex_4c.hex_1d.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_pushforward_closedImmersion_univ
import Theorems.hex_73.hex_47.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_pushforward_finite
import Theorems.hex_75.hex_30.Thm_WeilConjectures_TraceFormula_Finiteness_radicialPushforwardHyp
import Theorems.hex_48.hex_19.Thm_WeilConjectures_TraceFormula_ModEll_pnFin_succ
import Theorems.hex_5a.hex_95.Thm_WeilConjectures_TraceFormula_ModEll_pnFin_zero
import Theorems.hex_51.hex_ce.Thm_WeilConjectures_TraceFormula_NoetherProj_exists_finite_PS
import Theorems.hex_71.hex_b4.Thm_WeilConjectures_TraceFormula_Univ_quasiIsoModel_of_lamModelU

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Univ.perfectModelHyp`

P. Deligne, Cohomologie étale (SGA 4½), « Rapport sur la formule des traces », 4.9-4.12, pp. 95-98 (PDF pp. 100-103); SGA 4, Exposé XIV, 1.2. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ℓ : ℕ)

/-- **D4** : `PNFin ℓ` sous `RadicialPushforwardHyp`, `RqConstrHyp ℓ`, `RqVanishHyp ℓ`. -/
theorem pnFin (hrad : RadicialPushforwardHyp.{0}) (hc : RqConstrHyp ℓ) (hv : RqVanishHyp ℓ) :
    PNFin ℓ := by
  intro Ω _ _ hℓ N
  induction N with
  | zero => exact fun G hG _ i ↦ pnFin_zero hrad G hG i
  | succ N ih => exact fun G hG hℓG i ↦ pnFin_succ hrad hc hv hℓ N ih i G hG hℓG

end WeilConjectures.TraceFormula.ModEll

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

/-- **`i_*` preserves constructible torsion sheaves** (closed immersion, `X` locally
noetherian). -/
theorem isConstructibleTorsion_pushforward_closedImmersion {Z X : Scheme.{0}}
    [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i] {G : SmallEtaleAbelianSheaf Z}
    (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion ((smallEtalePushforward i).obj G) :=
  isConstructibleTorsion_pushforward_closedImmersion_univ i hG

end WeilConjectures.TraceFormula.Finiteness

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.Assembly

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ℓ : ℕ)

section Const

variable [Fact ℓ.Prime] {Y : Scheme.{0}}

lemma isConstructibleTorsion_const : IsConstructibleTorsion (const Y (Lam.{0} ℓ 0)) :=
  isConstructibleTorsion_constant Y (Lam.{0} ℓ 0)

lemma nsmul_id_Lam : ℓ • 𝟙 (Lam.{0} ℓ 0) = 0 := by
  ext ⟨x⟩
  apply ULift.ext
  change ℓ • x = 0
  have : (ℓ : ZMod (ℓ ^ (0 + 1))) = 0 := by
    rw [pow_one]; exact ZMod.natCast_self ℓ
  rw [nsmul_eq_mul, this, zero_mul]

lemma nsmul_id_const : ℓ • 𝟙 (const Y (Lam.{0} ℓ 0)) = 0 := by
  change ℓ • 𝟙 ((constantSheaf (smallEtaleSiteTopology Y) Ab.{1}).obj (Lam.{0} ℓ 0)) = 0
  rw [← (constantSheaf (smallEtaleSiteTopology Y) Ab.{1}).map_id, ← Functor.map_nsmul,
    nsmul_id_Lam, Functor.map_zero]

end Const

section Geom

variable {ℓ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hℓ : (ℓ : Ω) ≠ 0)
  {N : ℕ} {Y : Scheme.{0}} (j : Y ⟶ PS Ω N) [IsClosedImmersion j]

include hℓ j in
/-- **D6**: `Hⁱ(Y, ℤ/ℓ)` is finite for a closed `Y ⊂ ℙ^N_Ω`, under `PNFin ℓ`. -/
theorem finite_Hfin_of_closed (h : PNFin ℓ) (i : ℕ) : Finite (Hfin ℓ Y 0 i) := by
  let G := (smallEtalePushforward j).obj (const Y (Lam.{0} ℓ 0))
  have hG : IsConstructibleTorsion G :=
    isConstructibleTorsion_pushforward_closedImmersion j (isConstructibleTorsion_const ℓ)
  have hℓG : ℓ • 𝟙 G = 0 := nsmul_id_map (smallEtalePushforward j) (nsmul_id_const ℓ)
  have := h Ω hℓ N G hG hℓG i
  exact Finite.of_equiv _ (HClosedEquiv j (const Y (Lam.{0} ℓ 0)) i).toEquiv

include hℓ j in
/-- **D7**: `Hⁱ(Y, ℤ/ℓ) = 0` for `i > 2n`, under `NoetherProjHyp` and `PNCdHyp ℓ`. -/
theorem subsingleton_Hfin_of_noether (hrad : RadicialPushforwardHyp.{0})
    (hnoe : NoetherProjHyp) (hcd : PNCdHyp ℓ) (n : ℕ)
    (hs : SmoothOfRelativeDimension n (j ≫ ProjSpace.π Ω N)) (i : ℕ) (hi : 2 * n < i) :
    Subsingleton (Hfin ℓ Y 0 i) := by
  obtain ⟨π, hπ, -⟩ := hnoe Ω N n Y j inferInstance hs
  let G := (smallEtalePushforward π).obj (const Y (Lam.{0} ℓ 0))
  have hG : IsConstructibleTorsion G :=
    isConstructibleTorsion_pushforward_finite hrad genericSepFactorHyp π
      (isConstructibleTorsion_const ℓ)
  have hℓG : ℓ • 𝟙 G = 0 := nsmul_id_map (smallEtalePushforward π) (nsmul_id_const ℓ)
  have := hcd Ω hℓ n G hG hℓG i hi
  exact (HFiniteEquiv π (const Y (Lam.{0} ℓ 0)) i).toEquiv.symm.subsingleton

end Geom

section BaseChange

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))

/-- Replacing two equal arrows in a cartesian square. -/
lemma isPullback_congr' {C : Type*} [Category* C] {P X Y Z : C} {fst : P ⟶ X} {snd snd' : P ⟶ Y}
    {f f' : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (h₁ : snd = snd') (h₂ : f = f') :
    IsPullback fst snd' f' g := by
  subst h₁ h₂
  exact h

/-- `projectiveSpace.toSpec = ProjSpace.π`. -/
lemma projectiveSpace_toSpec_eq_π (N : ℕ) :
    WeilConjectures.projectiveSpace.toSpec k N = ProjSpace.π k N := by
  unfold WeilConjectures.projectiveSpace.toSpec ProjSpace.π
  congr 3

variable {N : ℕ} (i : X ⟶ PS k N) (hi : i ≫ ProjSpace.π k N = f)

include hi in
lemma isPullback_geomEmb :
    IsPullback (pullback.fst f (toBase k)) (geomEmb f i hi) i
      (ProjSpace.map k (AlgebraicClosure k) N) :=
  IsPullback.of_bot' (isPullback_congr' (IsPullback.of_hasPullback f (toBase k)) rfl hi.symm)
    (ProjSpace.isPullback_map k (AlgebraicClosure k) N)

include hi in
lemma geomEmb_π : geomEmb f i hi ≫ ProjSpace.π (AlgebraicClosure k) N = geomToSpec f :=
  IsPullback.lift_snd _ _ _ _

include hi in
lemma isClosedImmersion_geomEmb [IsClosedImmersion i] : IsClosedImmersion (geomEmb f i hi) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_geomEmb f i hi)
    inferInstance

include hi in
lemma smooth_geomEmb (n : ℕ) [SmoothOfRelativeDimension n f] :
    SmoothOfRelativeDimension n (geomEmb f i hi ≫ ProjSpace.π (AlgebraicClosure k) N) := by
  rw [geomEmb_π]
  have := smoothOfRelativeDimension_isStableUnderBaseChange n
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n)
    (IsPullback.of_hasPullback f (toBase k)) inferInstance

end BaseChange

section Assembly

variable (p : ℕ) [Fact p.Prime] [Fact ℓ.Prime]

lemma natCast_ne_zero_algebraicClosure {k : Type} [Field k] [CharP k p] (hℓ : ℓ ≠ p) :
    (ℓ : AlgebraicClosure k) ≠ 0 := by
  have hk : (ℓ : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p ℓ]
    intro hd
    rcases (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).1 hd with h
    exact hℓ h.symm
  rw [← map_natCast (algebraMap k (AlgebraicClosure k))]
  exact (map_ne_zero _).2 hk

/-- **Finitude** de `Hⁱ(X_k̄, ℤ/ℓ)` sous `RadicialPushforwardHyp`, `RqConstrHyp`, `RqVanishHyp`. -/
theorem modEll_finite_of (hrad : RadicialPushforwardHyp.{0}) (hc : RqConstrHyp ℓ)
    (hv : RqVanishHyp ℓ) (k : Type) [Field k] [CharP k p] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (hproj : WeilConjectures.IsProjectiveOver k f) (hℓ : ℓ ≠ p) (i : ℕ) :
    Finite (Hfin ℓ (geom f) 0 i) := by
  obtain ⟨N, j, hj, hjf⟩ := hproj
  rw [projectiveSpace_toSpec_eq_π] at hjf
  have : IsClosedImmersion (geomEmb f j hjf) := isClosedImmersion_geomEmb f j hjf
  exact finite_Hfin_of_closed (natCast_ne_zero_algebraicClosure ℓ p hℓ) (geomEmb f j hjf)
    (pnFin ℓ hrad hc hv) i

/-- **Vanishing** of `Hⁱ(X_k̄, ℤ/ℓ)` for `i > 2n`, under `RadicialPushforwardHyp`,
`NoetherProjHyp`, `PNCdHyp`. -/
theorem modEll_vanish_of (hrad : RadicialPushforwardHyp.{0}) (hnoe : NoetherProjHyp)
    (hcd : PNCdHyp ℓ) (k : Type) [Field k] [CharP k p] (n : ℕ) {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension n f]
    (hproj : WeilConjectures.IsProjectiveOver k f) (hℓ : ℓ ≠ p) (i : ℕ) (hi : 2 * n < i) :
    Subsingleton (Hfin ℓ (geom f) 0 i) := by
  obtain ⟨N, j, hj, hjf⟩ := hproj
  rw [projectiveSpace_toSpec_eq_π] at hjf
  have : IsClosedImmersion (geomEmb f j hjf) := isClosedImmersion_geomEmb f j hjf
  exact subsingleton_Hfin_of_noether (natCast_ne_zero_algebraicClosure ℓ p hℓ) (geomEmb f j hjf)
    hrad hnoe hcd n (smooth_geomEmb f j hjf n) i hi

/-- **D8: `ModEllHyp p ℓ`** under the named hypotheses `RadicialPushforwardHyp`,
`RqConstrHyp ℓ`, `RqVanishHyp ℓ`, `NoetherProjHyp`, `PNCdHyp ℓ`. -/
theorem modEllHyp_of (hrad : RadicialPushforwardHyp.{0}) (hc : RqConstrHyp ℓ)
    (hv : RqVanishHyp ℓ) (hnoe : NoetherProjHyp) (hcd : PNCdHyp ℓ) : ModEllHyp p ℓ := by
  intro k _ _ _ n X f hs _ hproj hℓ
  exact ⟨fun i ↦ modEll_finite_of ℓ p hrad hc hv k f hproj hℓ i,
    fun i hi ↦ modEll_vanish_of ℓ p hrad hnoe hcd k n f hproj hℓ i hi⟩

end Assembly

end WeilConjectures.TraceFormula.ModEll

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNCd

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.ModEll

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ℓ : ℕ)

/-- **`ModEllHyp p ℓ` without `PNCdHyp`**: under `RadicialPushforwardHyp`, `RqConstrHyp ℓ`,
`RqVanishHyp ℓ`, `NoetherProjHyp` and `PNHcCompareHyp ℓ`. -/
theorem modEllHyp_of_pnHcCompare (p : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hrad : RadicialPushforwardHyp.{0}) (hc : RqConstrHyp ℓ) (hv : RqVanishHyp ℓ)
    (hnoe : NoetherProjHyp) (hcmp : PNHcCompareHyp ℓ) :
    WeilConjectures.TraceFormula.Assembly.ModEllHyp p ℓ :=
  modEllHyp_of ℓ p hrad hc hv hnoe (pnCdHyp_of ℓ hc hv hcmp)

end WeilConjectures.TraceFormula.ModEll.PNCd

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.NoetherProj

open WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.ModEll WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.Assembly

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **`NoetherProjHyp` holds.** -/
theorem noetherProjHyp : NoetherProjHyp := by
  intro Ω _ _ N n Y j hj hs
  have : IsFinite j := inferInstance
  exact exists_finite_PS j (topologicalKrullDim_le_of_smooth (j ≫ ProjSpace.π Ω N) n)

end WeilConjectures.TraceFormula.NoetherProj

namespace WeilConjectures.TraceFormula.ModEll

theorem modEllHyp_of_pnHcCompare' (ℓ p : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hcmp : PNCd.PNHcCompareHyp ℓ) : Assembly.ModEllHyp p ℓ :=
  PNCd.modEllHyp_of_pnHcCompare ℓ p Finiteness.radicialPushforwardHyp (Rq.rqConstrHyp ℓ)
    (Rq.rqVanishHyp ℓ) NoetherProj.noetherProjHyp hcmp

/-- `ModEllHyp` without named hypotheses. -/
theorem modEllHyp (ℓ p : ℕ) [Fact p.Prime] [Fact ℓ.Prime] : Assembly.ModEllHyp p ℓ :=
  modEllHyp_of_pnHcCompare' ℓ p (PNHc.pnHcCompareHyp ℓ)

end WeilConjectures.TraceFormula.ModEll

noncomputable section

namespace WeilConjectures.TraceFormula.Lam

open CategoryTheory AlgebraicGeometry WeilConjectures.Etale WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula TensorProduct

set_option backward.isDefEq.respectTransparency.types false

universe u v

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Geom

variable (p : ℕ) [Fact p.Prime]

/-- For `X` smooth projective geometrically irreducible of dimension `n` and `ℓ ≠ p`, a
`LamModelU.{1}` (Godement truncated at `2n`). -/
theorem nonempty_geomModelU (k : Type) [Field k] [Finite k] [CharP k p] (n : ℕ) (X : Scheme.{0})
    (f : X ⟶ Spec (.of k)) (hs : SmoothOfRelativeDimension n f) (hg : GeometricallyIrreducible f)
    (hproj : IsProjectiveOver k f) (hℓ : ℓ ≠ p) :
    Nonempty (LamModelU.{0, 1} ℓ (geom f) (geomFrob p f)) :=
  ⟨geomModelU ℓ p f (2 * n) (ModEll.modEllHyp ℓ p k n X f hs hg hproj hℓ).2⟩

end Geom

end WeilConjectures.TraceFormula.Lam

noncomputable section

namespace WeilConjectures.TraceFormula.Lam

open CategoryTheory AlgebraicGeometry WeilConjectures.Etale WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal WeilConjectures.TraceFormula.Assembly

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable (p : ℕ) [Fact p.Prime]

/-- **C2 under the change of universe**: `QuasiIsoModelHyp`. -/
theorem quasiIsoModelHyp_of_lamUnivHyp (h : LamUnivHyp ℓ) : QuasiIsoModelHyp p ℓ := by
  intro k _ _ _ n X f hs hg hproj hℓ
  obtain ⟨h0, hv⟩ := ModEll.modEllHyp ℓ p k n X f hs hg hproj hℓ
  obtain ⟨M⟩ := nonempty_geomModelU ℓ p k n X f hs hg hproj hℓ
  exact h (geom f) (geomFrob p f) (2 * n) h0 hv M

/-- **`PerfectModelHyp` under the change of universe.** -/
theorem perfectModelHyp_of_lamUnivHyp (h : LamUnivHyp ℓ) : PerfectModelHyp p ℓ :=
  (perfectModelHyp_iff_quasiIsoModelHyp p ℓ).mpr (quasiIsoModelHyp_of_lamUnivHyp ℓ p h)

end WeilConjectures.TraceFormula.Lam

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Minimal WeilConjectures.TraceFormula.Assembly WeilConjectures.TraceFormula.Lam

universe u w

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {ν : ℕ} {L : Cx.{0, w} (ZMod (ℓ ^ (ν + 1)))} {N : ℕ}

variable {L₁ : Cx.{0, w} (ZMod (ℓ ^ (ν + 1 + 1)))}

section Assembly

variable (ℓ) {X : Scheme.{u}} {g : X ⟶ X}

/-- **The change of universe `LamUnivHyp` holds.** -/
theorem lamUnivHyp : LamUnivHyp ℓ := fun _ _ N hfin hvan M ↦
  quasiIsoModel_of_lamModelU ℓ M N hfin hvan

end Assembly

section Final

variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

/-- For all primes `p` and `ℓ`, every smooth projective geometrically irreducible variety over a finite field of characteristic `p` admits a perfect model of its `ℓ`-adic cohomology, compatible with the geometric Frobenius. -/
theorem _root_.solution : PerfectModelHyp p ℓ :=
  perfectModelHyp_of_lamUnivHyp ℓ p (lamUnivHyp ℓ)

end Final

end WeilConjectures.TraceFormula.Univ
