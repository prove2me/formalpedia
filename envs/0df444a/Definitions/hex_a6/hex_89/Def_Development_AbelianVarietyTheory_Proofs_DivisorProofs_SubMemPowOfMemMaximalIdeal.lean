-- Prove2me | Definitions.hex_a6.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemPowOfMemMaximalIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemPowOfMemMaximalIdeal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:08:16.67077+00:00
-- url     : https://prove2.me/theorems/a68936c9-3d22-50f4-8f8e-ddae998452bb
-- title:
--   Sub Mem Pow Of Mem Maximal Ideal
-- statement:
--   Definitions and structural lemmas for Sub Mem Pow Of Mem Maximal Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubMemPowOfMemMaximalIdeal.lean

import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.EtUniq
abbrev Gr (V : Type) [CommRing V] [IsLocalRing V] (k : ℕ) : Type :=
  ↥(maximalIdeal V ^ (k + 1)) ⧸ (maximalIdeal V • (⊤ : Submodule V ↥(maximalIdeal V ^ (k + 1))))
noncomputable instance (V : Type) [CommRing V] [IsLocalRing V] (k : ℕ) : Module (ResidueField V) (Gr V k) :=
  inferInstanceAs (Module (V ⧸ maximalIdeal V) (Gr V k))
noncomputable abbrev grModule {W V : Type} [CommRing W] [IsLocalRing W] [CommRing V] [IsLocalRing V]
    (θ : W →+* V) [IsLocalHom θ] (k : ℕ) : Module (ResidueField W) (Gr V k) :=
  Module.compHom _ (ResidueField.map θ)
end GlobalTheory.EtUniq


