-- Prove2me | solution 1 for Nikodym.Scaffold.box_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:06:24.068545+00:00
-- url     : https://prove2.me/submissions/077e52a9-fe50-4c22-bda7-e094a863c6a3

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution {S T : ℝ} (hST : S ≤ T) : box σ S ⊆ box σ T :=
  fun _ hx i ↦ (hx i).trans hST
end Nikodym.Scaffold
