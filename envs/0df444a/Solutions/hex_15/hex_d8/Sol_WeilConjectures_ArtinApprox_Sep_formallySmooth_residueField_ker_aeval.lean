-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Sep.formallySmooth_residueField_ker_aeval
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:20.734868+00:00
-- url     : https://prove2.me/submissions/ab0b91c9-3555-4098-8191-82745c0ee85c

import Mathlib
import Theorems.hex_f9.hex_4c.Thm_WeilConjectures_ArtinApprox_Sep_linearIndependent_pow_residueField_of_ker

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Sep.formallySmooth_residueField_ker_aeval`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Sep

open IsLocalRing MvPolynomial

universe u v

section Residue

variable {K : Type*}
  [Field K]
  {P : Type*}
  [CommRing P]
  [Algebra K P]
  {D : Type*}
  [CommRing D]
  [IsDomain D]
  [Algebra K D]

attribute [local instance] isPrime_ker_algHom

end Residue

section Smooth

variable {K : Type u} [Field K] {σ : Type v} {τ : Type*} [Fintype σ] [Fintype τ]

/-- The residue field of the ideal of a formal solution is formally smooth -/
theorem _root_.solution (ŷ : τ → MvPowerSeries σ K) :
    Algebra.FormallySmooth K (ResidueField (Localization.AtPrime (kerAeval ŷ))) := by
  have := isDomain_mvPowerSeries' K σ
  set L := ResidueField (Localization.AtPrime (kerAeval ŷ))
  have : Algebra.EssFiniteType K L :=
    inferInstanceAs (Algebra.EssFiniteType K
      (Localization.AtPrime (kerAeval ŷ) ⧸ maximalIdeal (Localization.AtPrime (kerAeval ŷ))))
  obtain hK | ⟨p, hp, hpK⟩ := CharP.exists' K
  · have : PerfectField K := PerfectField.ofCharZero
    exact Algebra.FormallySmooth.of_perfectField
  have : ExpChar K p := .prime hp.out
  have H : ∀ s : Finset L, LinearIndepOn K id (s : Set L) →
      LinearIndepOn K (· ^ p) (s : Set L) := by
    intro s hs
    let e := (s : Set L).toFinite.equivFin
    have hz : LinearIndependent K fun i : Fin (Nat.card (s : Set L)) ↦ (e.symm i : L) :=
      (hs.comp _ e.symm.injective)
    have := linearIndependent_pow_residueField_of_ker (aeval (R := K) (Sum.elim MvPowerSeries.X ŷ))
      p (fun n a ha ↦ linearIndependent_pow_mvPowerSeries p a ha) _ hz
    have h2 := this.comp _ e.injective
    unfold LinearIndepOn
    convert h2 using 1
    funext x
    simp
  obtain ⟨s, hs, Hs⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hp.out H
  have : Algebra.IsSeparable (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L := by
    have e : IntermediateField.adjoin K (Set.range ((↑) : s → L)) =
        IntermediateField.adjoin K (s : Set L) := by
      congr 1
      ext x
      simp
    rw [e]
    exact Hs
  exact .of_algebraicIndependent_of_isSeparable hs.1

end Smooth

end WeilConjectures.ArtinApprox.Sep
end

end
