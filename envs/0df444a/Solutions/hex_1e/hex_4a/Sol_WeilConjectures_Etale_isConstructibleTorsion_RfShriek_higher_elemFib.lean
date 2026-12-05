-- Prove2me | solution 1 for WeilConjectures.Etale.isConstructibleTorsion_RfShriek_higher_elemFib
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:00.142237+00:00
-- url     : https://prove2.me/submissions/8bd8b4b2-4893-4084-9964-285d2ef063dd

import Mathlib
import Theorems.hex_6a.hex_1f.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_higherDirectImage_P1
import Theorems.hex_6f.hex_c3.Thm_WeilConjectures_PoincareDuality_shriekGen_torsion
import Theorems.hex_c5.hex_ea.Thm_WeilConjectures_Etale_exact_pushforward_and_isZero_higherDirectImage_of_isFinite
import Theorems.hex_94.hex_a3.Thm_WeilConjectures_Etale_isConstructibleTorsion_pushforward_of_isFinite
import Theorems.hex_e6.hex_58.Thm_WeilConjectures_Etale_isConstructibleTorsion_shriek_shriekGen
import Theorems.hex_44.hex_96.Thm_WeilConjectures_Etale_nonempty_higherDirectImage_comp_iso_of_preservesHomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isConstructibleTorsion_RfShriek_higher_elemFib`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

open WeilConjectures WeilConjectures.Etale in

/-- $R^qf_!(j_!\Lambda)$ is constructible for an elementary fibration -/
theorem _root_.solution (ℓ : ℕ)
    [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (hℓ : IsUnit (ℓ : A))
    (D : WeilConjectures.P1Proper.ElemFib.ElemFibData A) {W V : Scheme.{0}} (e : W ⟶ D.X)
    [IsOpenImmersion e] [QuasiCompact e] (j : V ⟶ W) [Etale j] [IsSeparated j] [QuasiCompact j]
    (ν q : ℕ) :
    IsConstructibleTorsion ((WeilConjectures.Etale.RfShriek.higher e D.f q).obj
      (WeilConjectures.PoincareDuality.shriekGen ℓ j ν)) := by

  have hA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have hP : IsLocallyNoetherian (WeilConjectures.ProjLine.P1 A) := inferInstance
  have hX : IsLocallyNoetherian D.X := LocallyOfFiniteType.isLocallyNoetherian D.π

  have h1 : IsConstructibleTorsion ((WeilConjectures.Etale.shriek e).obj
      (WeilConjectures.PoincareDuality.shriekGen ℓ j ν)) :=
    WeilConjectures.Etale.isConstructibleTorsion_shriek_shriekGen ℓ e j ν
  have t1 : ℓ ^ (ν + 1) • 𝟙 ((WeilConjectures.Etale.shriek e).obj
      (WeilConjectures.PoincareDuality.shriekGen ℓ j ν)) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_nsmul,
      WeilConjectures.PoincareDuality.shriekGen_torsion, CategoryTheory.Functor.map_zero]

  have h4 : IsConstructibleTorsion ((smallEtalePushforward D.π).obj
      ((WeilConjectures.Etale.shriek e).obj (WeilConjectures.PoincareDuality.shriekGen ℓ j ν))) :=
    WeilConjectures.Etale.isConstructibleTorsion_pushforward_of_isFinite D.π h1
  have t4 : ℓ ^ (ν + 1) • 𝟙 ((smallEtalePushforward D.π).obj
      ((WeilConjectures.Etale.shriek e).obj (WeilConjectures.PoincareDuality.shriekGen ℓ j ν))) =
      0 := by
    rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_nsmul, t1,
      CategoryTheory.Functor.map_zero]
  have hu : IsUnit ((ℓ ^ (ν + 1) : ℕ) : A) := by
    rw [Nat.cast_pow]
    exact hℓ.pow _

  have h5 := WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_higherDirectImage_P1 K h4
    (ℓ ^ (ν + 1)) hu t4 q

  have hex := (WeilConjectures.Etale.exact_pushforward_and_isZero_higherDirectImage_of_isFinite
    D.π).1
  obtain ⟨i⟩ := WeilConjectures.Etale.nonempty_higherDirectImage_comp_iso_of_preservesHomology
    D.π (WeilConjectures.ProjLine.P1.π A) ((WeilConjectures.Etale.shriek e).obj
      (WeilConjectures.PoincareDuality.shriekGen ℓ j ν)) q
  have h6 := (isConstructibleTorsion_iso i).2 h5
  rw [D.fac] at h6
  exact h6
end

end
