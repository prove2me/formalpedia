-- Prove2me | Definitions.hex_d6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonoHom
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonoHom
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T15:00:16.659426+00:00
-- url     : https://prove2.me/theorems/d6208c18-45e0-59da-9937-a3dd7abb1c2b
-- title:
--   Exists Mono Hom
-- statement:
--   Definitions and structural lemmas for Exists Mono Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMonoHom.lean

import Mathlib
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermIdeal
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ConeMono
noncomputable section
namespace GlobalTheory.MonoHom
variable {X : Type} [AddCommGroup X] {K : Type} [Field K]
def pform {ι : Type} (e : Module.Basis ι ℤ X) (i j : ι) : LinearMap.BilinForm ℤ X :=
  (e.coord i).smulRight (e.coord j)
end GlobalTheory.MonoHom
namespace GlobalTheory.MonoHom
end GlobalTheory.MonoHom


