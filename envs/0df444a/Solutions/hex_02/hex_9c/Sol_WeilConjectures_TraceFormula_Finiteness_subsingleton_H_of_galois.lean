-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_galois
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:39.700152+00:00
-- url     : https://prove2.me/submissions/9e6d2b71-0e0b-4212-9cad-67ae881581f0

import Mathlib
import Definitions.hex_d6.hex_32.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroupMain
import Definitions.hex_1e.hex_2e.Def_WeilConjectures_TraceFormula_FinitenessCdFieldSylow
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_81.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy2
import Theorems.hex_98.hex_7b.Thm_WeilConjectures_TraceFormula_Finiteness_exists_splitNbhd
import Theorems.hex_87.hex_1d.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_pGroup

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_galois`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale CategoryTheory.Abelian

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Red

variable (F M : Type) [Field F] [Field M] [Algebra F M] [FiniteDimensional F M] [IsGalois F M]

/-- Cohomological dimension of a field via a Galois trivialization -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    (hK : ∀ (E : IntermediateField F M) (m : ℕ),
      Subsingleton ((constZN (SpecK E) ℓ).H (m + 2)))
    (N : SmallEtaleAbelianSheaf (SpecK F)) (A : Ab.{1}) [Finite (ToType A)]
    (e : (restr (jM F M)).obj N ≅ LC A) (hℓN : ℓ • 𝟙 N = 0) (m : ℕ) :
    Subsingleton (N.H (m + 2)) := by
  obtain ⟨P⟩ : Nonempty (Sylow ℓ Gal(M/F)) := inferInstance
  let E : IntermediateField F M := IntermediateField.fixedField (P : Subgroup Gal(M/F))
  have : IsGalois E M := IsGalois.tower_top_of_isGalois F E M
  have hP : IsPGroup ℓ Gal(M/E) := by
    have h2 : E.fixingSubgroup = (P : Subgroup Gal(M/F)) := IntermediateField.fixingSubgroup_fixedField _
    exact P.isPGroup'.of_equiv ((MulEquiv.subgroupCongr h2.symm).trans
      (IntermediateField.fixingSubgroupEquiv E))

  have hd : Nat.Coprime (Module.finrank F E) ℓ := by
    have h1 : Module.finrank E M = Nat.card (P : Subgroup Gal(M/F)) :=
      IntermediateField.finrank_fixedField_eq_card _
    have h2 := Module.finrank_mul_finrank F E M
    have h3 := IsGalois.card_aut_eq_finrank F M
    have h4 := Subgroup.card_mul_index (P : Subgroup Gal(M/F))
    have hpos : 0 < Nat.card (P : Subgroup Gal(M/F)) := Nat.card_pos
    have hidx : Module.finrank F E = (P : Subgroup Gal(M/F)).index := by
      rw [h1] at h2
      rw [← h3, ← h4, mul_comm] at h2
      exact Nat.eq_of_mul_eq_mul_left hpos h2
    rw [hidx]
    exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).2
      P.not_dvd_index))

  let ρ : SpecK E ⟶ SpecK F := (etaleObj F E).hom
  have : IsFinite ρ := isFinite_specMap F E
  have hρ : jM E M ≫ ρ = jM F M := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  let eE : (restr (jM E M)).obj ((restr ρ).obj N) ≅ LC A :=
    restrCompIso (jM E M) ρ (jM F M) hρ N ≪≫ e
  have hℓE : ℓ • 𝟙 ((restr ρ).obj N) = 0 := by
    ext W s
    rw [nsmul_hom_app']
    have h := nsmul_hom_app' (𝟙 N) ℓ ((etaleMap ρ).obj W.unop) s
    rw [hℓN] at h
    exact h.symm
  have hE : Subsingleton (((restr ρ).obj N).H (m + 2)) :=
    subsingleton_H_of_pGroup E M ℓ hP (hK E) (Nat.card (ToType A)) ((restr ρ).obj N) A le_rfl
      ⟨eE⟩ hℓE m
  have hPush : Subsingleton (((smallEtalePushforward ρ).obj ((restr ρ).obj N)).H (m + 2)) :=
    (HFiniteEquiv ρ ((restr ρ).obj N) (m + 2)).toEquiv.subsingleton

  refine ⟨fun x y ↦ ?_⟩
  have key : ∀ z : N.H (m + 2), z = 0 := by
    intro z
    have hdz : Module.finrank F E • z = 0 := by
      rw [← H_map_nsmul_id_apply,
        ← trace_unit ρ (hasFibDegree_spec F E) N, H_map_comp_apply]
      exact (congrArg (Sheaf.H.map (trace ρ N) (m + 2)) (hPush.elim _ 0)).trans (map_zero _)
    have hℓz : ℓ • z = 0 := by
      rw [← H_map_nsmul_id_apply, hℓN, H_map_zero_apply]
    obtain ⟨a, b, hab⟩ := (Nat.Coprime.isCoprime hd)
    calc z = ((a * Module.finrank F E + b * ℓ : ℤ)) • z := by rw [hab, one_smul]
      _ = a • ((Module.finrank F E : ℤ) • z) + b • ((ℓ : ℤ) • z) := by
        rw [add_smul, mul_smul, mul_smul]
      _ = 0 := by
        rw [natCast_zsmul, natCast_zsmul, hdz, hℓz, smul_zero, smul_zero, add_zero]
  rw [key x, key y]

end Red

end WeilConjectures.TraceFormula.Finiteness
end

end
