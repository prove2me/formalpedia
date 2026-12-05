-- Prove2me | solution 1 for WeilConjectures.Etale.finite_constant_cohomology_of_finite_mu
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:45.191164+00:00
-- url     : https://prove2.me/submissions/ce9746eb-5dc8-4a30-8bef-2d595c79cbc6

import Mathlib
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Theorems.hex_d1.hex_78.Thm_AddCommGroup_exists_finite_product_zmod
import Theorems.hex_b5.hex_b7.Thm_WeilConjectures_Etale_constant_zmod_iso_mu

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_constant_cohomology_of_finite_mu`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

private def finiteReductionHIso {X : Scheme.{0}} {F G : SmallEtaleAbelianSheaf X}
    (e : F ≅ G) (q : ℕ) : F.H q ≃+ G.H q where
  toFun := Sheaf.H.map e.hom q
  invFun := Sheaf.H.map e.inv q
  left_inv x := by rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
  right_inv x := by rw [← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply]
  map_add' := map_add _

private theorem finite_constant_of_finite_cyclic_factors
    (X : Scheme.{0}) (G : Type) [hG : AddCommGroup G]
    (ι : Type) [hι : Fintype ι] (n : ι → ℕ)
    (e : G ≃+ ((i : ι) → ZMod (n i))) (q : ℕ)
    (h : ∀ i, Finite ((constZN X (n i)).H q)) :
    Finite ((const X (AddCommGrpCat.of (ULift.{1} G))).H q) := by
  classical
  letI hSheafBiproducts : HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
    Abelian.hasFiniteBiproducts
  let Ai : ι → Ab.{1} := fun i => AddCommGrpCat.of (ULift.{1} (ZMod (n i)))
  let A : Ab.{1} := AddCommGrpCat.of (ULift.{1} G)
  let eAb : A ≅ ⨁ Ai :=
    AddEquiv.toAddCommGrpIso
      (AddEquiv.ulift.trans (e.trans (AddEquiv.piCongrRight fun i => AddEquiv.ulift.symm))) ≪≫
        (AddCommGrpCat.biproductIsoPi Ai).symm
  let eSheaf : const X A ≅ ⨁ (fun i => const X (Ai i)) :=
    (constantSheaf _ _).mapIso eAb ≪≫ (constantSheaf _ _).mapBiproduct Ai
  let T : SmallEtaleAbelianSheaf X ⥤ Ab.{1} :=
    Abelian.extFunctorObj (const X (AddCommGrpCat.of (ULift.{1} ℤ))) q
  let eH := T.mapIso eSheaf ≪≫ T.mapBiproduct (fun i => const X (Ai i)) ≪≫
    AddCommGrpCat.biproductIsoPi (fun i => T.obj (const X (Ai i)))
  letI hFactors (i : ι) : Finite ((const X (Ai i)).H q) := by
    simpa only [Ai, const, constZN, ZN] using h i
  letI hTFactors (j : ι) : Finite ↑(T.obj (const X (Ai j))) := hFactors j
  letI hPi : Finite ↑(AddCommGrpCat.of ((j : ι) → ↑(T.obj (const X (Ai j))))) :=
    inferInstanceAs (Finite ((j : ι) → ↑(T.obj (const X (Ai j)))))
  exact Finite.of_injective eH.hom (ConcreteCategory.bijective_of_isIso eH.hom).injective

/-- Finiteness with finite constant coefficients from finiteness with $\mu_n$ -/
theorem _root_.solution
    {k : Type} [hk : Field k] [hclosed : IsAlgClosed k]
    {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k))
    (G : Type) [hG : AddCommGroup G] [hFiniteG : Finite G]
    (hOrder : (Nat.card G : k) ≠ 0) (q : ℕ)
    (hCyclic : ∀ (n : ℕ) [NeZero n], (n : k) ≠ 0 → Finite ((mu X n).H q)) :
    Finite ((const X (AddCommGrpCat.of (ULift.{1} G))).H q) := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.exists_finite_product_zmod G
  letI finiteIndex : Fintype ι := hι
  have hcard : Nat.card G = ∏ i, n i := by
    rw [Nat.card_congr e.toEquiv, Nat.card_pi]
    simp only [Nat.card_zmod]
  have hfactor (i : ι) : (n i : k) ≠ 0 := by
    have hdiv : n i ∣ Nat.card G := by
      rw [hcard]
      exact Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    obtain ⟨a, ha⟩ := hdiv
    intro hz
    apply hOrder
    rw [ha, Nat.cast_mul, hz, zero_mul]
  apply finite_constant_of_finite_cyclic_factors X G ι n e q
  intro i
  letI nonzeroFactor : NeZero (n i) := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hn i))⟩
  letI hMu : Finite ((mu X (n i)).H q) := hCyclic (n i) (hfactor i)
  obtain ⟨eMu⟩ := WeilConjectures.Etale.constant_zmod_iso_mu c (n i) (hfactor i)
  exact (finiteReductionHIso eMu q).toEquiv.finite_iff.2 hMu

end WeilConjectures.Etale
end

end
