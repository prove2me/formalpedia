-- Prove2me | solution 1 for WeilConjectures.Etale.isAlgOver_baseK_algPt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:06.27667+00:00
-- url     : https://prove2.me/submissions/a11d7ba5-10af-4d01-a6c8-4eda4166aee7

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isAlgOver_baseK_algPt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry WeilConjectures.Etale
open WeilConjectures.PoincareDuality.AcycLocal (baseK IsAlgOver)

open WeilConjectures WeilConjectures.Etale in

/-- The algebraic geometric point at a point is algebraic over its residue field -/
theorem _root_.solution {O : Type} [CommRing O] (x : Spec (.of O)) :
    IsAlgOver (baseK (algPt (Spec (.of O)) x)).hom := by
  have hxP : x.asIdeal.IsPrime := PrimeSpectrum.isPrime x
  let κ := (Spec (.of O)).residueField x
  let L := x.asIdeal.ResidueField
  let e := Scheme.Spec.residueFieldIso (.of O) x
  let ι : L →+* AlgebraicClosure κ := (algebraMap κ (AlgebraicClosure κ)).comp e.inv.hom
  let ψ : O →+* AlgebraicClosure κ := ι.comp (algebraMap O L)
  have hgeom : Spec.map (CommRingCat.ofHom ψ) = algPt (Spec (.of O)) x := by
    change _ = Spec.map (CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ))) ≫
      (Spec (.of O)).fromSpecResidueField x
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    simp only [← Spec.map_comp]
    congr 1
  have hbase : (baseK (algPt (Spec (.of O)) x)).hom = ψ := by
    rw [← hgeom]
    simp only [baseK, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rfl
  rw [hbase]
  intro z
  let R := O ⧸ x.asIdeal
  letI : Algebra L (AlgebraicClosure κ) := ι.toAlgebra
  letI : Algebra R (AlgebraicClosure κ) := (ι.comp (algebraMap R L)).toAlgebra
  have : IsScalarTower R L (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.IsAlgebraic R L := IsLocalization.isAlgebraic L (nonZeroDivisors R)
  have hzL : IsAlgebraic L z := by
    obtain ⟨p, hp, hpz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := κ) z
    refine ⟨p.map e.hom.hom, (Polynomial.map_ne_zero_iff e.hom.hom.injective).mpr hp, ?_⟩
    have hcomp : (algebraMap L (AlgebraicClosure κ)).comp e.hom.hom = algebraMap κ (AlgebraicClosure κ) := by
      refine RingHom.ext fun c ↦ ?_
      change algebraMap κ (AlgebraicClosure κ) ((e.hom ≫ e.inv).hom c) = _
      rw [e.hom_inv_id]
      rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
    exact hpz
  have hzR : IsAlgebraic R z := hzL.restrictScalars R
  obtain ⟨y, hy0, hyint⟩ := hzR.exists_integral_multiple
  have hinj : Function.Injective (algebraMap R (AlgebraicClosure κ)) :=
    ι.injective.comp (Ideal.injective_algebraMap_quotient_residueField x.asIdeal)
  have hψc : ∀ c, ψ c = algebraMap R (AlgebraicClosure κ) (Ideal.Quotient.mk _ c) := by
    intro c
    change ι (algebraMap O L c) = ι (algebraMap R L (Ideal.Quotient.mk _ c))
    rw [Ideal.algebraMap_quotient_residueField_mk]
  have hψ : ψ = (algebraMap R (AlgebraicClosure κ)).comp (Ideal.Quotient.mk x.asIdeal) :=
    RingHom.ext fun c ↦ hψc c
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨c, ?_, ?_⟩
  · rw [hψc]
    exact fun h ↦ hy0 (hinj (h.trans (map_zero _).symm))
  · obtain ⟨q, hqm, hq⟩ := hyint
    have hl : q ∈ Polynomial.lifts (Ideal.Quotient.mk x.asIdeal) :=
      (Polynomial.mem_lifts q).2 (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective q)
    obtain ⟨p, hpq, -, hpm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hqm
    refine ⟨p, hpm, ?_⟩
    rw [hψ, ← Polynomial.eval₂_map, hpq, RingHom.comp_apply, ← Algebra.smul_def]
    exact hq
end

end
