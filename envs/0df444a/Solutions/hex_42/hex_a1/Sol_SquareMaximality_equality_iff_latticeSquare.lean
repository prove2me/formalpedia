-- Prove2me | solution 1 for SquareMaximality.equality_iff_latticeSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:27:50.709259+00:00
-- url     : https://prove2.me/submissions/1ff4933d-bbc4-4af3-9e99-9962ce482f58

import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Definitions.hex_bd.hex_cd.Def_SquareMaximality_Theorem
import Theorems.hex_15.hex_81.Thm_SquareMaximality_paper_equality_iff_latticeSquare


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
universe uV uE
namespace SquareMaximality
theorem _root_.solution
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n :=
  paper_equality_iff_latticeSquare hn S hcard
end SquareMaximality
