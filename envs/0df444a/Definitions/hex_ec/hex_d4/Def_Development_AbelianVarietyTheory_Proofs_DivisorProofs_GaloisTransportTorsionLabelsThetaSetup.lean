-- Prove2me | Definitions.hex_ec.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransportTorsionLabelsThetaSetup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransportTorsionLabelsThetaSetup
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T02:31:06.143248+00:00
-- url     : https://prove2.me/theorems/ecd42292-7df1-5a01-8764-bf79ba3487cb
-- title:
--   Galois Transport Torsion Labels Theta Setup
-- statement:
--   Definitions and structural lemmas for Galois Transport Torsion Labels Theta Setup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTransportTorsionLabelsThetaSetup.lean

import Mathlib
import Definitions.hex_cf.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLab
import Definitions.hex_1f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutomorphismActsOnDeeperLevelLabelsStatement
import Definitions.hex_72.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupLabellingTransportGaloisConjugateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Poinc
end GlobalTheory.Poinc


