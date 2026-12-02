-- Prove2me | Definitions.hex_8e.hex_cf.Def_HodgeComputerFormal_CechDeRham_LocalAPI
-- name    : HodgeComputerFormal_CechDeRham_LocalAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:01:06.190264+00:00
-- url     : https://prove2.me/theorems/8ecf583e-bc64-560f-a227-90cb73148050
-- title:
--   HodgeComputer definitions: CechDeRham LocalAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_LocalAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Local.lean

import Definitions.hex_49.hex_a6.Def_HodgeComputerFormal_CechDeRham_Local
import Theorems.hex_14.hex_dc.Thm_HodgeComputer_Formal_CechDeRham_local_theorems

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham

universe u

section CechExactAPI

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

theorem cechAugExact_of_split {m : ℕ} (V : Fin m → X.Opens) (W : X.Opens)
    (hVW : ∀ i, V i ≤ W) (i₀ : Fin m) (hi₀ : W ≤ V i₀) (p : ℕ) :
    CechAugExact sX V W hVW p :=
  HodgeComputer.Formal.CechDeRham.local_theorems.{u}.cechAugExact_of_split sX V W hVW i₀ hi₀ p

theorem pureDoubleCechColMap_isQuasiIso {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p : ℕ)
    (hcolExact : ∀ (a : ℕ) (α : Fin (a + 1) → Fin m),
      CechAugExact sX (fun j => opensInter V α ⊓ D j) (opensInter V α) (fun _ => inf_le_left) p) :
    (pureDoubleCechColMap sX V D p).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.local_theorems.{u}.pureDoubleCechColMap_isQuasiIso sX V D p hcolExact

theorem pureDoubleCechRowMap_isQuasiIso {m k : ℕ} (V : Fin m → X.Opens) (D : Fin k → X.Opens)
    (p : ℕ)
    (hrowExact : ∀ (b : ℕ) (β : Fin (b + 1) → Fin k),
      CechAugExact sX (fun i => V i ⊓ opensInter D β) (opensInter D β) (fun _ => inf_le_right) p) :
    (pureDoubleCechRowMap sX V D p).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.local_theorems.{u}.pureDoubleCechRowMap_isQuasiIso sX V D p hrowExact

theorem cechAugExact_of_affine [X.IsSeparated] {W : X.Opens} (hW : IsAffineOpen W)
    {m : ℕ} (V : Fin m → X.Opens) (hVaff : ∀ i, IsAffineOpen (V i))
    (hcov : ⨆ i : Fin m, V i = W) (p : ℕ) :
    CechAugExact sX V W (fun i => by rw [← hcov]; exact le_iSup V i) p :=
  HodgeComputer.Formal.CechDeRham.local_theorems.{u}.cechAugExact_of_affine sX hW V hVaff hcov p

end CechExactAPI

end HodgeComputer.CechDeRham


