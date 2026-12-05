-- Prove2me | Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
-- name    : WeilConjectures_Etale_GaloisCechHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:55:05.764134+00:00
-- url     : https://prove2.me/theorems/b5ad3299-5761-5fdd-9b54-eb59b78e9df2
-- title:
--   Faces of the Čech nerve of a Galois covering of fields
-- statement:
--   Let $K\subseteq A\subseteq B$ be finite separable extensions with $B/A$ Galois, and consider the one-member covering $\operatorname{Spec}B\to\operatorname{Spec}A$ in the étale site of $\operatorname{Spec}K$. Its $n$-th Čech nerve is $\operatorname{Spec}R_n$ with $R_n=B\otimes_A\cdots\otimes_AB$ ($n+1$ factors). This bundle records how the face maps of the nerve act: on the spectra (`nerveMap_left`), on global sections (`gammaIso_face`, `gammaHom_face`) and on units (`gmEquiv_map`), and that the Čech differential of $\mathbb G_m$ corresponds to the multiplicative differential on the units of the $R_n$ (`gmEquiv_dC`).
--
--   This is a heavy companion: it holds these face computations, which the bundle defining the nerve isomorphisms leaves aside.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e9.hex_f7.Thm_WeilConjectures_GaloisCohomology_face_comp_iotan
import Definitions.hex_55.hex_78.Def_WeilConjectures_Etale_GaloisCech

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Faces of the Čech nerve of a Galois covering of fields -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.Etale.GaloisCech

open WeilConjectures.GaloisCohomology

set_option backward.isDefEq.respectTransparency.types false

section Ring

variable (A B : Type) [Field A] [Field B] [Algebra A B] [FiniteDimensional A B] [IsGalois A B]
  (n : ℕ)

end Ring

section Schemes

variable (K : Type) [Field K]

variable (A B : Type) [Field A] [Field B] [Algebra K A] [Algebra K B] [Algebra A B]
  [IsScalarTower K A B] [FiniteDimensional K A] [FiniteDimensional K B]
  [Algebra.IsSeparable K A] [Algebra.IsSeparable K B]

variable [FiniteDimensional A B] [IsGalois A B] (n : ℕ)

lemma nerveMap_left (σ : Fin (n + 2) → (galoisFamily K A B).ι) (i : Fin (n + 2)) :
    (Cech.nerveMap (galoisFamily K A B) σ (Fin.succAbove i)).left ≫
        (nerveIso K A B n (σ ∘ Fin.succAbove i)).hom =
      (nerveIso K A B (n + 1) σ).hom ≫ Spec.map (CommRingCat.ofHom (face A B n i).toRingHom) := by
  apply (isLimitOfPreserves Scheme.Spec (ringConeIsLimit A B n)).hom_ext
  rintro (_ | k)
  · change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Rn A B n))) =
      _ ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Rn A B n)))
    have hf : (face A B n i).toRingHom.comp (algebraMap A (Rn A B n)) =
        algebraMap A (Rn A B (n + 1)) := (face A B n i).comp_algebraMap
    rw [Category.assoc, nerveIso_hom_base, Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hf, nerveIso_hom_base]
    exact congr_arg (fun f ↦ f.left) (Cech.nerveMap_base (galoisFamily K A B) σ (Fin.succAbove i))
  · change _ ≫ Spec.map (CommRingCat.ofHom (ιn A B n k).toRingHom) =
      _ ≫ Spec.map (CommRingCat.ofHom (ιn A B n k).toRingHom)
    have hk : (face A B n i).toRingHom.comp (ιn A B n k).toRingHom =
        (ιn A B (n + 1) (i.succAbove k)).toRingHom := congr_arg AlgHom.toRingHom (WeilConjectures.GaloisCohomology.face_comp_iotan A B n i k)
    rw [Category.assoc, nerveIso_hom_proj, Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hk, nerveIso_hom_proj]
    exact congr_arg (fun f ↦ f.left) (Cech.nerveMap_proj (galoisFamily K A B) σ (Fin.succAbove i) k)

lemma gammaIso_face (σ : Fin (n + 2) → (galoisFamily K A B).ι) (i : Fin (n + 2)) :
    Scheme.Γ.map (Cech.nerveMap (galoisFamily K A B) σ (Fin.succAbove i)).left.op ≫
        (gammaIso K A B (n + 1) σ).hom =
      (gammaIso K A B n (σ ∘ Fin.succAbove i)).hom ≫
        CommRingCat.ofHom (face A B n i).toRingHom := by
  have key : (nerveIso K A B (n + 1) σ).inv ≫
      (Cech.nerveMap (galoisFamily K A B) σ (Fin.succAbove i)).left =
      Spec.map (CommRingCat.ofHom (face A B n i).toRingHom) ≫
        (nerveIso K A B n (σ ∘ Fin.succAbove i)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← nerveMap_left, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp only [gammaIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.op_inv]
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp, key, op_comp, Functor.map_comp,
    Category.assoc, Category.assoc]
  congr 1
  exact Scheme.ΓSpecIso_naturality _

lemma gammaHom_face (σ : Fin (n + 2) → (galoisFamily K A B).ι) (i : Fin (n + 2))
    (x : Γ((Cech.nerve (galoisFamily K A B) (σ ∘ Fin.succAbove i)).left, ⊤)) :
    gammaHom K A B (n + 1) σ
        ((Cech.nerveMap (galoisFamily K A B) σ (Fin.succAbove i)).left.appTop x) =
      face A B n i (gammaHom K A B n (σ ∘ Fin.succAbove i) x) :=
  congr($(gammaIso_face K A B n σ i).hom x)

lemma gmEquiv_map (σ : Fin (n + 2) → (galoisFamily K A B).ι) (i : Fin (n + 2))
    (s : ToType ((Gm (SpecK K)).obj.obj (op (Cech.nerve (galoisFamily K A B) (σ ∘ Fin.succAbove i))))) :
    gmEquiv K A B (n + 1) σ
        ((Gm (SpecK K)).obj.map (Cech.nerveMap (galoisFamily K A B) σ (Fin.succAbove i)).op s) =
      Additive.ofMul (Units.map (face A B n i : Rn A B n →* Rn A B (n + 1))
        (Additive.toMul (gmEquiv K A B n (σ ∘ Fin.succAbove i) s))) := by
  apply Additive.toMul.injective
  apply Units.ext
  simp only [gmEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, toMul_ofMul, Units.coe_map,
    MonoidHom.coe_coe]
  rw [Gm.unit_map, gammaHom_face]

lemma gmEquiv_dC (m : ℕ) (b : Cech.Cochain (galoisFamily K A B) (Gm (SpecK K)).obj m)
    (σ : Fin (m + 2) → (galoisFamily K A B).ι) :
    gmEquiv K A B (m + 1) σ (Cech.dC (galoisFamily K A B) (Gm (SpecK K)).obj m b σ) =
      dU A B m (gmEquiv K A B m (fun _ ↦ PUnit.unit) (b (fun _ ↦ PUnit.unit))) := by
  rw [Cech.dC_apply, map_sum, dU_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, gmEquiv_map]
  rfl

end Schemes

end WeilConjectures.Etale.GaloisCech


