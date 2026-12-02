-- Prove2me | Definitions.hex_cf.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_GMatExists
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_GMatExists
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T18:08:05.988166+00:00
-- url     : https://prove2.me/theorems/cf557c5c-5803-522a-b472-a25c37c1fa55
-- title:
--   GMat Exists
-- statement:
--   Definitions and structural lemmas for GMat Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/FlatSectionExtension/GMatExists.lean

import Mathlib
import Definitions.hex_dc.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_ChartRange
import Definitions.hex_6c.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_SigmaLocal
import Definitions.hex_a3.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_SigmaDisj
import Definitions.hex_ff.hex_60.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_GlueSection
import Definitions.hex_b3.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_SectionExt
import Definitions.hex_ae.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_LocMatExists
import Definitions.hex_5c.hex_49.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_LocMatNat
import Definitions.hex_53.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_LocMatUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto UpperTheory.Gal.KunnethLefschetz.G.PX
namespace UpperTheory.Gal.KunnethLefschetz.G.PX
variable {K : Type} [CommRing K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z}
  {D : E.LineData Y} {d : ℕ}
end UpperTheory.Gal.KunnethLefschetz.G.PX


