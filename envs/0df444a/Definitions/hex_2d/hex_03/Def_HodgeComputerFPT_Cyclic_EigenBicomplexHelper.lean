-- Prove2me | Definitions.hex_2d.hex_03.Def_HodgeComputerFPT_Cyclic_EigenBicomplexHelper
-- name    : HodgeComputerFPT_Cyclic_EigenBicomplexHelper
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:12:34.414021+00:00
-- url     : https://prove2.me/theorems/2d030e21-e67f-557f-b6d6-f69075fe4a7f
-- title:
--   HodgeComputer definitions: Cyclic EigenBicomplexHelper
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_Cyclic_EigenBicomplexHelper` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_64.hex_19.Def_HodgeComputerFPT_Cyclic_EigenComplexHelper

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section EigenBicomplexHelperSec

variable {K : Type u} [Field K] [CharZero K]

def eigenCechBicomplex {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {ωY : Y ⟶ Y} (hωYs : ωY ≫ sY = sY) (U : FinAffineCover Y) {m : ℕ}
    (ρ : Fin m → Fin U.m) (hωY : ∀ i : Fin U.m, U.open_ i ≤ ωY ⁻¹ᵁ U.open_ i) (μ : K) :
    KBicomplex.{u, u} K where
  obj p q := ∀ α : Fin (q + 1) → Fin m,
    deRhamEigenSub (secPullback hωYs (eigenOpensInter_le_preimage U U ωY id hωY (ρ ∘ α))) μ p
  dH p q := eigenCechBicomplex_dH hωYs U ρ hωY μ p q
  dV p q := eigenCechBicomplex_dV hωYs U ρ hωY μ p q
  dH_dH p q := LinearMap.ext fun c => by
    funext α; exact Subtype.ext (LinearMap.congr_fun (deRhamDiff_comp_eq_zero K _ p) (c α).1)
  dV_dV p q := LinearMap.ext fun c => by
    funext α
    exact Subtype.ext (congrFun (LinearMap.congr_fun (cechDiff_comp_cechDiff sY (U.open_ ∘ ρ) p q) (fun β => (c β).1)) α)
  comm p q := LinearMap.ext fun c => by
    funext α; apply Subtype.ext
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamSecRes sY (opensInter_le_face U.open_ (ρ ∘ α) k) (p + 1)
        (deRhamDiff K _ p (c (α ∘ k.succAbove)).1) =
      deRhamDiff K _ p (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sY (opensInter_le_face U.open_ (ρ ∘ α) k) p (c (α ∘ k.succAbove)).1)
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by
      rw [map_zsmul]; congr 1
      exact deRhamMap_diff (secRes sY (opensInter_le_face U.open_ (ρ ∘ α) k)) p (c (α ∘ k.succAbove)).1

end EigenBicomplexHelperSec

end FptCyclicHomotopy


