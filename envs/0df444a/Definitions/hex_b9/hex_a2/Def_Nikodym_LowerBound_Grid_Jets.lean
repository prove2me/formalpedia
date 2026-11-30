-- Prove2me | Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
-- name    : Nikodym_LowerBound_Grid_Jets
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T17:38:17.336802+00:00
-- url     : https://prove2.me/theorems/b9a211c5-9f54-5f68-8743-ca7080f54a90
-- title:
--   Jets
-- statement:
--   Definitions and structural lemmas for Jets, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Jets.lean

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_06.hex_b4.Thm_Nikodym_LowerBound_le_jetIdeal_left

set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
section GridJets
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)
noncomputable def gridJetsLinearMap :
    (MvPolynomial (Fin d) K ⧸ I) →ₗ[K] ∀ x : Fin d → F, JetSpace I (liftPt x) r :=
  LinearMap.pi fun x ↦
    (Ideal.quotientMapₐ (jetIdeal I (liftPt x) r) (AlgHom.id K (MvPolynomial (Fin d) K))
      fun _ hf ↦ le_jetIdeal_left I (liftPt x) r hf).toLinearMap
end GridJets
end Nikodym.LowerBound


