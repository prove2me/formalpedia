-- Prove2me | Definitions.hex_2d.hex_d3.Def_V7_Proofs_Stage4AboveTwo_Identity
-- name    : V7_Proofs_Stage4AboveTwo_Identity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:02:21.562145+00:00
-- url     : https://prove2.me/theorems/2dd35945-df2c-4eaa-a130-322dd19eb6ff
-- title:
--   Identity
-- statement:
--   Definitions and structural lemmas for Identity, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwo/Identity.lean

import Definitions.hex_23.hex_74.Def_V7_Proofs_Stage4AboveTwo_WeightBalance
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage4AboveTwoIdentity
noncomputable def forwardC (n : ℕ) (u : ScalarSeq)
    (A : VectorSeq d) : VectorSeq d :=
  fun k => Nat.rec (u n • A n)
    (fun j previous =>
      if j < n then
        previous + u (n - j - 1) • (A (n - j - 1) - A (n - j))
      else previous) k
noncomputable def inverseRev (n : ℕ) (u : ScalarSeq)
    (C : VectorSeq d) : VectorSeq d :=
  fun k => Nat.rec ((1 / u n) • C 0)
    (fun j previous =>
      if j < n then
        previous + (1 / u (n - j - 1)) • (C (j + 1) - C j)
      else previous) k
noncomputable def inverseA (n : ℕ) (u : ScalarSeq)
    (C : VectorSeq d) : VectorSeq d :=
  fun i => inverseRev n u C (n - i)
noncomputable def dualP (n : ℕ) (u : ScalarSeq)
    (C : VectorSeq d) (k : ℕ) : Point d :=
  (1 / u (n - (k + 1))) • C (k + 1) -
    weightedSum (k + 1)
      (fun j => 1 / u (n - (j + 1)) - 1 / u (n - j)) C
end V7.Stage4AboveTwoIdentity
namespace V7
end V7


