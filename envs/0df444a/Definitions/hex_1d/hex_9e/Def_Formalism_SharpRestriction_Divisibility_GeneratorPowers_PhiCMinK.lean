-- Prove2me | Definitions.hex_1d.hex_9e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinK
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinK
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:01:05.667535+00:00
-- url     : https://prove2.me/theorems/1d9ef122-b0cd-55bd-8d9c-c40abc111008
-- title:
--   Phi CMin K
-- statement:
--   Definitions and structural lemmas for Phi CMin K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinK.lean

import Definitions.hex_98.hex_d5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinR
import Definitions.hex_47.hex_b9.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinI
import Definitions.hex_59.hex_51.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinC
import Definitions.hex_29.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinE
import Definitions.hex_91.hex_dc.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinF
import Definitions.hex_d4.hex_75.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin
open NumberField Module Formalism.MainNotions.ModuliIntegralCharts Matrix
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y] {d : ℕ}
def muC (E : Type) [Field E] [NumberField E] : ℝ :=
  Real.sqrt ((finrank ℚ E : ℝ) * ((((discr E).natAbs : ℝ) ^ 2)⁻¹) ^ ((1 : ℝ) / finrank ℚ E) / 2)
def Kmat (b : Basis (Fin d) ℤ Y) (u : 𝓞 E) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a c => (b.repr (u • b c) a : ℝ)
section Main
variable {cj : E → E} (hcj : ∀ (φ : E →+* ℂ) (z : E), φ (cj z) = star (φ z))
include hcj
end Main
end Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin


