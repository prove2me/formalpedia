-- Prove2me | Definitions.hex_a7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianModelLocalizationTransferStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianModelLocalizationTransferStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:30:11.606349+00:00
-- url     : https://prove2.me/theorems/a781fc4b-1be9-56dc-8aa1-975c90a5378b
-- title:
--   Semiabelian Model Localization Transfer Statement
-- statement:
--   Definitions and structural lemmas for Semiabelian Model Localization Transfer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianModelLocalizationTransferStatement.lean

import Mathlib
import Definitions.hex_72.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianModelLocalizationTransfer
import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj Matrix Topology
open Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CubeFib GlobalTheory.LieMet GlobalTheory.LieHt GlobalTheory.LocM.Frm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.Toroidal GlobalTheory.HeightParts GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.BdFib
attribute [local instance] Over.cartesianMonoidalCategory


