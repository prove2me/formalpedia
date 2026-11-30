-- Prove2me | solution 1 for FongoSync.Laws.merge_assoc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T08:07:58.880703+00:00
-- url     : https://prove2.me/submissions/6a1b7b22-528f-4824-9856-c9cbdadc008e

import Definitions.hex_a9.hex_5b.Def_FongoSync_Examples
import Definitions.hex_ae.hex_71.Def_FongoSync_Model
import Definitions.hex_f2.hex_2c.Def_FongoSync_Run
import Definitions.hex_d4.hex_17.Def_FongoSync_Laws
import Theorems.hex_9e.hex_a5.Thm_FongoSync_merge_assoc


set_option autoImplicit false
open FongoSync FongoSync.Laws
open FongoSync
variable {V : Type} [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V]
namespace FongoSync.Laws
theorem _root_.solution (s : Strategy) (a b c : Option (Entry V)) :
    merge s (merge s a b) c = merge s a (merge s b c) :=
  FongoSync.merge_assoc s a b c
end FongoSync.Laws
