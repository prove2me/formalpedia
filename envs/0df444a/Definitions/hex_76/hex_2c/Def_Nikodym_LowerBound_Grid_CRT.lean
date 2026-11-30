-- Prove2me | Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
-- name    : Nikodym_LowerBound_Grid_CRT
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:13:19.065118+00:00
-- url     : https://prove2.me/theorems/762c24ac-1883-57d0-a318-de144bf2903a
-- title:
--   CRT
-- statement:
--   Definitions and structural lemmas for CRT, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
section Comaximal
variable {x y : Fin d → K}
end Comaximal
section CRT
variable {ι : Type*} [Finite ι] {x : ι → Fin d → K}
variable (I : Ideal (MvPolynomial (Fin d) K))
end CRT
section LinearMap
variable {ι : Type*} (I : Ideal (MvPolynomial (Fin d) K)) (x : ι → Fin d → K) (r : ℕ)
noncomputable def jetsLinearMap :
    MvPolynomial (Fin d) K →ₗ[K] ∀ i, MvPolynomial (Fin d) K ⧸ jetIdeal I (x i) r where
  toFun f i := Ideal.Quotient.mk (jetIdeal I (x i) r) f
  map_add' f g := by
    ext i
    simp
  map_smul' c f := by
    ext i
    exact Submodule.Quotient.mk_smul _ _ _
variable {x}
end LinearMap
section Grid
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
end Grid
end Nikodym.LowerBound


