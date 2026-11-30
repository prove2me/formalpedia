-- Prove2me | solution 1 for Nikodym.Scaffold.emb_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:44:33.407401+00:00
-- url     : https://prove2.me/submissions/98544f57-8eb2-432a-966f-24d53657531c

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
namespace Nikodym.Scaffold
theorem _root_.solution (x : R) (i : ι) : emb σ x i = σ i x := rfl
end Nikodym.Scaffold
