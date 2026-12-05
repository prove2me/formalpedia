-- Prove2me | solution 1 for WeilConjectures.Etale.fibreRestriction_eq_fiberTrace
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:19.313684+00:00
-- url     : https://prove2.me/submissions/29a1d47f-de7c-4e72-b151-fcd617a2160b

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison
import Definitions.hex_bd.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGeometric

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.fibreRestriction_eq_fiberTrace`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CompactTrace

open WeilConjectures WeilConjectures.Etale in

/-- Reading the stalk trace on the geometric fibre -/
theorem _root_.solution {P S : Scheme.{0}} (f : P ⟶ S)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) {U W : Scheme.{0}} (a : W ⟶ P)
    [AlgebraicGeometry.Etale a] (j : U ⟶ W) [AlgebraicGeometry.Etale j] (Λ : Ab.{1}) (q : ℕ)
    (eU : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
        ((higherDirectImage f q).obj (sourceCoefficient a j Λ))) ≃+
      SmallEtaleCohomology (pullback f s) (sourceFiberCoefficient a j (pullback.fst f s) Λ) q)
    (eF : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
        ((higherDirectImage f q).obj (targetCoefficient a Λ))) ≃+
      SmallEtaleCohomology (pullback f s) (targetFiberCoefficient a (pullback.fst f s) Λ) q)
    (heF : ∀ y, cohomologyToStalk (pullback.snd f s) q _
        (Sheaf.H.map (targetFiberIso a (pullback.fst f s) Λ).inv q (eF y)) =
      stalkBaseChange f s q (targetCoefficient a Λ) y)
    (htr : ∀ y, eF (stalkTrace a j f s q Λ y) = Sheaf.H.map (fiberTrace a j (pullback.fst f s) Λ) q (eU y))
    (w : SmallEtaleCohomology (pullback f s) (sourceFiberCoefficient a j (pullback.fst f s) Λ) q)
    (R : SmallEtaleCohomology (pullback f s) (targetFiberCoefficient a (pullback.fst f s) Λ) q)
    (hR : cohomologyToStalk (pullback.snd f s) q _ (Sheaf.H.map (targetFiberIso a (pullback.fst f s) Λ).inv q R) =
      stalkBaseChange f s q (targetCoefficient a Λ) (stalkTrace a j f s q Λ (eU.symm w))) :
    R = Sheaf.H.map (fiberTrace a j (pullback.fst f s) Λ) q w := by
  have hinj : Function.Injective (Sheaf.H.map (targetFiberIso a (pullback.fst f s) Λ).inv q) := by
    intro x y hxy
    have h := congrArg (Sheaf.H.map (targetFiberIso a (pullback.fst f s) Λ).hom q) hxy
    rwa [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, Iso.inv_hom_id, Sheaf.H.map_id_apply,
      Sheaf.H.map_id_apply] at h
  have hcts : Function.Injective (cohomologyToStalk (pullback.snd f s) q
      ((smallEtalePullback (pullback.fst f s)).obj (targetCoefficient a Λ))) := by
    have := WeilConjectures.PoincareDuality.TraceFK.isIso_germ_topEtale_id (K := Ω)
      ((higherDirectImage (pullback.snd f s) q).obj
        ((smallEtalePullback (pullback.fst f s)).obj (targetCoefficient a Λ))).obj
    exact ((ConcreteCategory.bijective_of_isIso
      ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).toPresheafFiber (topEtale _)
        (WeilConjectures.HigherDirectImage.Sp.tP (𝟙 (Spec (.of Ω))))
        ((higherDirectImage (pullback.snd f s) q).obj
          ((smallEtalePullback (pullback.fst f s)).obj (targetCoefficient a Λ))).obj)).comp
      ((WeilConjectures.PoincareDuality.TraceFK.bijective_higherGlobalSection_sepClosed (pullback.snd f s) q
        ((smallEtalePullback (pullback.fst f s)).obj (targetCoefficient a Λ))).comp
        (WeilConjectures.P1Proper.ElemFib.extTopEquiv _ q).symm.bijective)).1
  have ht := htr (eU.symm w)
  rw [eU.apply_symm_apply] at ht
  apply hinj
  apply hcts
  rw [hR, ← ht, heF]
end

end
