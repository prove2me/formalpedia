-- Prove2me | solution 1 for Nikodym.Scaffold.card_image_base_of_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:36:46.620551+00:00
-- url     : https://prove2.me/submissions/25c5db1d-f8a6-43de-af35-fc54c0d6021e

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_f3.hex_c8.Thm_Nikodym_Scaffold_base_injOn

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
variable (n q k)
variable {n q k}
namespace Nikodym.Scaffold
theorem _root_.solution [DecidableEq R] (S : Scaffold b σ φ K₀ K₁)
    (hρ' : 2 * ρ * Real.sqrt (Fintype.card ι) < 1) (hq : 1 ≤ q) {B : Finset (Fin k → R)}
    (hB : B ⊆ digitSpace S n q k ρ) : (B.image (base n q k)).card = B.card :=
  Finset.card_image_of_injOn ((base_injOn S hρ' hq).mono (Finset.coe_subset.mpr hB))
end Nikodym.Scaffold
