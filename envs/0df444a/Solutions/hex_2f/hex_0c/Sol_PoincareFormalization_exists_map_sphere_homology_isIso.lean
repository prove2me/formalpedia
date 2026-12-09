-- Prove2me | solution 1 for PoincareFormalization.exists_map_sphere_homology_isIso
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-09T14:18:53.968153+00:00
-- url     : https://prove2.me/submissions/a1a34700-dc28-4a15-8f7b-491e9b091ed3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_14.hex_69.Thm_Hatcher_Singular_sphere_homology
import Theorems.hex_b4.hex_e4.Thm_PoincareFormalization_exists_map_sphere_homologyMap_eq

/-!
# A map from the sphere realizing a generator of `Hₙ(X; ℤ) ≅ ℤ`

For an `(n-1)`-connected space `X` (`n ≥ 2`) with `Hₙ(X; ℤ) ≅ ℤ`, we find `f : Sⁿ → X` with
`f_* : Hₙ(Sⁿ; ℤ) → Hₙ(X; ℤ)` an isomorphism:

* `Hₙ(Sⁿ; ℤ) ≅ ℤ` (`Hatcher.Singular.sphere_homology`, proved); let `α ∈ Hₙ(Sⁿ)` correspond to
  `1`, so `α` generates `Hₙ(Sⁿ)`;
* by the surjectivity of the Hurewicz map (imported:
  `PoincareFormalization.exists_map_sphere_homologyMap_eq`) there is `f : Sⁿ → X` with
  `f_*(α) = c`, where `c ∈ Hₙ(X)` corresponds to `1 ∈ ℤ`;
* then `f_*` agrees with the composite isomorphism `Hₙ(Sⁿ) ≅ ℤ ≅ Hₙ(X)`, since both are
  `ℤ`-linear and send the generator `α` to `c`.
-/

set_option autoImplicit false

open CategoryTheory

theorem solution
    (n : ℕ) (hn : 2 ≤ n) (X : Type) [TopologicalSpace X] (x : X)
    (hconn : ∀ k : ℕ, k < n → Subsingleton (HomotopyGroup.Pi k X x))
    (hH : Nonempty (SP4Homology.H n X ≅ ModuleCat.of ℤ ℤ)) :
    ∃ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), X),
      IsIso (SP4Homology.map n f) := by
  obtain ⟨eX⟩ := hH
  -- `Hₙ(Sⁿ; ℤ) ≅ ℤ`.
  obtain ⟨eS⟩ : Nonempty (SP4Homology.H n ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      ≅ ModuleCat.of ℤ ℤ) :=
    (Hatcher.Singular.sphere_homology ℤ n).2.1 (by omega)
  -- `α := eS⁻¹ 1` generates `Hₙ(Sⁿ)`: each `y` is `m • α` with `m := eS y ∈ ℤ`.
  have hα : Submodule.span ℤ {eS.inv.hom (1 : ℤ)} = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y => Submodule.mem_span_singleton.2 ⟨eS.hom.hom y, ?_⟩
    rw [← LinearMap.map_smul]
    convert Iso.hom_inv_id_apply eS y using 2
    exact mul_one _
  -- A map from the sphere sending `α` to the generator `c := eX⁻¹ 1` of `Hₙ(X)`.
  obtain ⟨f, hf⟩ := PoincareFormalization.exists_map_sphere_homologyMap_eq n hn X x hconn _ hα
    (eX.inv.hom (1 : ℤ))
  refine ⟨f, ?_⟩
  -- `f_*` is the composite isomorphism `Hₙ(Sⁿ) ≅ ℤ ≅ Hₙ(X)`: after precomposing with `eS⁻¹`,
  -- both sides are `ℤ`-linear maps out of `ℤ` that agree at `1`.
  have key : SP4Homology.map n f = eS.hom ≫ eX.inv := by
    rw [← Iso.inv_comp_eq]
    ext1
    exact LinearMap.ext_ring hf
  rw [key]
  infer_instance
