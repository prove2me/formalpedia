-- Prove2me | Definitions.hex_43.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCanLat
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_FormalCanLat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:23:31.052201+00:00
-- url     : https://prove2.me/theorems/4373cda9-fba6-53aa-90c0-f71e63648838
-- title:
--   Formal Can Lat
-- statement:
--   Definitions and structural lemmas for Formal Can Lat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FormalCanLat.lean

import Mathlib
import Definitions.hex_81.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CanExtOfCharts
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.LogKS GlobalTheory.LogDR GlobalTheory.CanExtM
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CanExtM
def FormalCanLat : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (l : Level H) (k : Type) [Field k] [CharZero k]
    (m d : ℕ) (t : SAB H (Sp (ChartRing k m d))) (P : PELUnif (IsLocalRing.maximalIdeal (ChartRing k m d)) t)
    (gam : Fin m → levelForms H l.M' P.D.toPre.X),
    IsMonomial P.D.toPre (bdParam k m d) (fun i => gam i) → IsPartOfBasis gam →
    ∃ (c : GlobalTheory.LogDR.Chart t (show (Sp (ChartRing k m d)).Opens from PrimeSpectrum.basicOpen (∏ i, bdParam k m d i)))
      (L : Submodule Γ(Sp (ChartRing k m d), c.U.1) (HdR c.A)),
      c.U.1 = ⊤ ∧ IsCanLattice (spMap (Int.castRingHom (ChartRing k m d))) c L
end GlobalTheory.CanExtM


