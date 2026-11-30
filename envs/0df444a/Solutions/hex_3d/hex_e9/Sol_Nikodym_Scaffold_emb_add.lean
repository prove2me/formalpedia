-- Prove2me | solution 1 for Nikodym.Scaffold.emb_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:05:47.737379+00:00
-- url     : https://prove2.me/submissions/196f1535-9ed7-479e-8b11-4b7e5b6a3077

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
namespace Nikodym.Scaffold
theorem _root_.solution (x y : R) : emb σ (x + y) = emb σ x + emb σ y := map_add _ x y
end Nikodym.Scaffold
