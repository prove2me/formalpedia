-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_fibre_isIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:44:25.969474+00:00
-- url     : https://prove2.me/submissions/51ec0c6b-eac5-48cb-9b49-04462b20808c

import Mathlib
import Theorems.hex_fd.hex_10.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_of_locallyProjective_of_closedPoint
import Theorems.hex_f2.hex_28.Thm_WeilConjectures_Etale_relativeChartAt_baseChange
import Theorems.hex_50.hex_16.Thm_WeilConjectures_Etale_relativeChartData_fibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_fibre_isIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

universe u

namespace WeilConjectures.Etale

variable {U P Y U' P' Y' : Scheme.{u}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

theorem higherShriekBaseChange_app (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    (higherShriekBaseChange j p j' p' hJ hP q).app F =
      higherDirectImageBaseChange hP q ((shriek j).obj F) ≫
        (higherDirectImage p' q).map ((shriekCartesianIso j i u j' hJ).hom.app F) := by
  simp [higherShriekBaseChange, higherDirectImageBaseChangeNat]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

/-- The relative chart trace remains an isomorphism on the fibre over a $K$-point -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (φ : B →ₐ[K] K) (d : ℕ)
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u : X ⟶ Spec (.of (MvPolynomial (Fin d) B))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    {f : X ⟶ Spec (.of B)} [SmoothOfRelativeDimension d f]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin d) B))) = f)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin d) B))))) (hC : LocallyProjective K C.p)
    (c : Model f) (hc : LocallyProjective K c.p)
    (hiso : ∀ ν, IsIso ((relativeChartAt ℓ hℓ B d u a ha C hC hu c hc).app ν)) :
    ∃ (Xs : Scheme.{0}) (vX : Xs ⟶ X) (us : Xs ⟶ Spec (.of (MvPolynomial (Fin d) K)))
      (fs : Xs ⟶ Spec (.of K)) (aus : Model us)
      (Cs : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))))) (cs : Model fs)
      (vPc : cs.P ⟶ c.P) (_ : TopologicalSpace.NoetherianSpace Xs) (_ : Flat us)
      (_ : LocallyOfFinitePresentation us) (_ : LocallyQuasiFinite us) (_ : SmoothOfRelativeDimension d fs)
      (_ : IsFinite aus.p) (haus : LocallyProjective K aus.p) (hCs : LocallyProjective K Cs.p)
      (hcs : LocallyProjective K cs.p)
      (hus : us ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = fs),
      IsPullback vX cs.j c.j vPc ∧ IsPullback vPc cs.p c.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) ∧
        ∀ ν, IsIso ((relativeChartAt ℓ hℓ K d us aus haus Cs hCs hus cs hcs).app ν) := by
  obtain ⟨Xs, vX, us, -, fs, aus, -, Cs, -, cs, vPu, -, vPC, -, vPc, hN, hFl, hLfp, hLqf, -, -, -, hSm,
    hAf, hAproj, -, -, hCproj, -, hcs, hus, -, hJa, hPa, -, -, hJC, hPC, -, -, hJc, hPc⟩ :=
    relativeChartData_fibre φ d u u hu hu a a C C hC hC c hc
  refine ⟨Xs, vX, us, fs, aus, Cs, cs, vPc, hN, hFl, hLfp, hLqf, hSm, hAf, hAproj, hCproj, hcs, hus, hJc, hPc,
    fun ν ↦ ?_⟩
  have e := relativeChartAt_baseChange ℓ hℓ φ d u a ha C hC hu c hc us aus hAproj Cs hCproj hus cs hcs
    hJa hPa hJC hPC hJc hPc ν
  have hφs : Function.Surjective φ.toRingHom := fun k ↦ ⟨algebraMap K B k, φ.commutes k⟩
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hφs
  have hL : (ℓ ^ (ν + 1)) • 𝟙 ((CurveTr.Lseq ℓ).obj ν) = 0 := by
    ext y
    change ((ℓ ^ (ν + 1)) • y : ULift.{1} (ZMod (ℓ ^ (ν + 1)))) = 0
    apply ULift.ext
    change (ℓ ^ (ν + 1)) • y.down = 0
    rw [nsmul_eq_mul]
    simp
  have hF : (ℓ ^ (ν + 1)) • 𝟙 ((CurveTr.Dsh ℓ X).obj ν) = 0 := by
    change (ℓ ^ (ν + 1)) • 𝟙 ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).obj ((CurveTr.Lseq ℓ).obj ν)) = 0
    rw [← (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map_id, ← Functor.map_nsmul, hL, Functor.map_zero]
  have hn : 0 < ℓ ^ (ν + 1) := pow_pos (Fact.out : ℓ.Prime).pos _
  have hβ : IsIso ((higherShriekBaseChangeLevels ℓ c.j c.p cs.j cs.p hJc hPc (2 * d)).app ν) := by
    have h1 : IsIso ((higherShriekBaseChange c.j c.p cs.j cs.p hJc hPc (2 * d)).app
        ((CurveTr.Dsh ℓ X).obj ν)) := by
      rw [higherShriekBaseChange_app]
      exact isIso_higherShriekBaseChange_of_locallyProjective_of_closedPoint K K c.j c.p hc
        (Spec.map (CommRingCat.ofHom φ.toRingHom)) hPc cs.j hJc _ hn hF (2 * d)
    simp only [higherShriekBaseChangeLevels, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp]
    infer_instance
  haveI := hiso ν
  have : IsIso ((higherShriekBaseChangeLevels ℓ c.j c.p cs.j cs.p hJc hPc (2 * d)).app ν ≫
      (relativeChartAt ℓ hℓ K d us aus hAproj Cs hCproj hus cs hcs).app ν) := by
    rw [← e]; infer_instance
  exact IsIso.of_isIso_comp_left ((higherShriekBaseChangeLevels ℓ c.j c.p cs.j cs.p hJc hPc (2 * d)).app ν) _

end WeilConjectures.Etale
end

end
