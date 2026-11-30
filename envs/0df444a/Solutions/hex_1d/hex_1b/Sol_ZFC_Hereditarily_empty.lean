-- Prove2me | solution 1 for ZFC.Hereditarily.empty
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T13:29:40.48013+00:00
-- url     : https://prove2.me/submissions/0564377e-6c1a-4bd6-941e-b0e35782a749

import Definitions.hex_d1.hex_e0.Def_ZFC_hereditary
import Theorems.hex_7f.hex_76.Thm_ZFC_eq_empty_or_nonempty


universe u

variable {p : ZFC.{u} → Prop} {x : ZFC.{u}}
namespace ZFC

theorem _root_.solution : Hereditarily p x → p ∅ := by
  refine ZFC.inductionOn x ?_
  intro y ih h
  rcases ZFC.eq_empty_or_nonempty y with rfl | ⟨a, ha⟩
  · exact h.self
  · exact ih a ha (h.mem ha)


end ZFC
