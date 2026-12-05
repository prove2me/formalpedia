-- Prove2me | Definitions.hex_1e.hex_2e.Def_WeilConjectures_TraceFormula_FinitenessCdFieldSylow
-- name    : WeilConjectures_TraceFormula_FinitenessCdFieldSylow
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:22.887454+00:00
-- url     : https://prove2.me/theorems/1e2e2f55-1ddf-5a1d-8718-906f7616e1d9
-- title:
--   Cohomology functoriality and degrees of field extensions
-- statement:
--   - `H_map_comp_apply`, `H_map_zero_apply`, `H_map_nsmul_id_apply`: functoriality of $H^n$ in the sheaf.
--   - `restrCompIso`: restriction along a composite of étale maps.
--   - For a separable $E/F$: the number of geometric points of $\operatorname{Spec}E$ over an algebraically closed point of $\operatorname{Spec}F$ is $[E:F]$ (`natCard_fibPt_spec`, `hasFibDegree_spec`).
--
--   **Formalization Note.** $\operatorname{Spec}E\to\operatorname{Spec}F$ is registered as finite.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology
import Definitions.hex_ef.hex_16.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroupInd
import Definitions.hex_a8.hex_db.Def_WeilConjectures_TraceFormula_FinitenessTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology functoriality and degrees of field extensions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale CategoryTheory.Abelian

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section HMap

variable {X : Scheme.{0}} {F G K : SmallEtaleAbelianSheaf X}

lemma H_map_comp_apply (f : F ⟶ G) (g : G ⟶ K) {n : ℕ} (x : F.H n) :
    Sheaf.H.map (f ≫ g) n x = Sheaf.H.map g n (Sheaf.H.map f n x) := by
  simp only [Sheaf.H.map_apply, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]

lemma H_map_zero_apply {n : ℕ} (x : F.H n) : Sheaf.H.map (0 : F ⟶ G) n x = 0 := by
  rw [Sheaf.H.map_apply, Ext.mk₀_zero, Ext.comp_zero]

lemma H_map_nsmul_id_apply (d : ℕ) {n : ℕ} (x : F.H n) : Sheaf.H.map (d • 𝟙 F) n x = d • x := by
  induction d with
  | zero => rw [zero_nsmul, H_map_zero_apply, zero_nsmul]
  | succ d ih =>
    rw [succ_nsmul, Sheaf.H.map_apply, Ext.mk₀_add, Ext.comp_add, ← Sheaf.H.map_apply, ih,
      Ext.comp_mk₀_id, succ_nsmul]

end HMap

/-- Restriction along `j'` then `j` is restriction along `j''` when `j' ≫ j = j''`. -/
def restrCompIso {X Y Z : Scheme.{0}} (j' : Z ⟶ Y) (j : Y ⟶ X) [AlgebraicGeometry.Etale j']
    [AlgebraicGeometry.Etale j] (j'' : Z ⟶ X) [AlgebraicGeometry.Etale j''] (h : j' ≫ j = j'')
    (N : SmallEtaleAbelianSheaf X) :
    (restr j').obj ((restr j).obj N) ≅ (restr j'').obj N := by
  subst h
  exact ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun W ↦ N.obj.mapIso (MorphismProperty.Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (W.unop.hom ≫ j') ≫ j = W.unop.hom ≫ j' ≫ j
      simp) :
        (etaleMap (j' ≫ j)).obj W.unop ≅ (etaleMap j).obj ((etaleMap j').obj W.unop)).op)
    (fun {W W'} f ↦ by
      simp only [Functor.mapIso_hom, Iso.op_hom]
      change N.obj.map _ ≫ N.obj.map _ = N.obj.map _ ≫ N.obj.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1))

section Fib

variable (F E : Type) [Field F] [Field E] [Algebra F E] [Algebra.IsSeparable F E]

theorem natCard_fibPt_spec (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ SpecK F) :
    Nat.card (FibPt (Spec.map (CommRingCat.ofHom (algebraMap F E))) s) = Module.finrank F E := by
  let _ : Algebra F Ω := (Spec.preimage s).hom.toAlgebra
  have hs : Spec.map (CommRingCat.ofHom (algebraMap F Ω)) = s := Spec.map_preimage s
  let e : FibPt (Spec.map (CommRingCat.ofHom (algebraMap F E))) s ≃ (E →ₐ[F] Ω) :=
    { toFun := fun t ↦
        { toRingHom := (Spec.preimage t.1).hom
          commutes' := fun r ↦ by
            have h1 : Spec.map (CommRingCat.ofHom (algebraMap F E) ≫ Spec.preimage t.1) = s := by
              rw [Spec.map_comp, Spec.map_preimage]
              exact t.2
            have h2 := Spec.map_injective (h1.trans hs.symm)
            exact congrArg (fun g : CommRingCat.of F ⟶ CommRingCat.of Ω ↦ g.hom r) h2 }
      invFun := fun ψ ↦ ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom), by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hs]
        congr 2
        ext r
        exact ψ.commutes r⟩
      left_inv := fun t ↦ Subtype.ext (by
        change Spec.map (CommRingCat.ofHom (Spec.preimage t.1).hom) = t.1
        exact Spec.map_preimage t.1)
      right_inv := fun ψ ↦ by
        ext x
        change (Spec.preimage (Spec.map (CommRingCat.ofHom ψ.toRingHom))).hom x = ψ x
        rw [Spec.preimage_map]
        rfl }
  rw [Nat.card_congr e, ← Field.finSepDegree_eq_of_isAlgClosed,
    Field.finSepDegree_eq_finrank_of_isSeparable]

lemma hasFibDegree_spec [FiniteDimensional F E] :
    HasFibDegree (Spec.map (CommRingCat.ofHom (algebraMap F E))) (Module.finrank F E) :=
  fun Ω _ _ s ↦ natCard_fibPt_spec F E Ω s

/-- `Spec E ⟶ Spec F` is finite for a finite extension. Registered as an instance. -/
instance isFinite_specMap [FiniteDimensional F E] :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap F E))) := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

end Fib

end WeilConjectures.TraceFormula.Finiteness


