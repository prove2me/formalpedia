-- Prove2me | solution 1 for Nikodym.MultiQuad.Admissible.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:58:59.850793+00:00
-- url     : https://prove2.me/submissions/ebfc73d1-4cca-47bb-ad18-2417be8fc33a

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
namespace Nikodym.MultiQuad
namespace Admissible
theorem _root_.solution {s t : Finset ℕ} (hts : t ⊆ s) (hs : Admissible s) : Admissible t :=
  ⟨fun a ha ↦ hs.one_lt a (hts ha), fun a ha ↦ hs.squarefree a (hts ha),
    fun a ha b hb hab ↦ hs.coprime a (hts ha) b (hts hb) hab⟩
end Admissible
end Nikodym.MultiQuad
