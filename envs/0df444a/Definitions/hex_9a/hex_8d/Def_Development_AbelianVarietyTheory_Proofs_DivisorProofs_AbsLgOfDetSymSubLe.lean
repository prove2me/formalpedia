-- Prove2me | Definitions.hex_9a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfDetSymSubLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfDetSymSubLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:10:35.410376+00:00
-- url     : https://prove2.me/theorems/9a8de12e-db61-563b-ab17-0870bb183d12
-- title:
--   Abs Lg Of Det Sym Sub Le
-- statement:
--   Definitions and structural lemmas for Abs Lg Of Det Sym Sub Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLgOfDetSymSubLe.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_fa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSetBLogDivLe
import Definitions.hex_49.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightComparisonLocalGreenStatement
import Definitions.hex_7e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBoundStatement
import Definitions.hex_ff.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumValuationLogLeLogDiscriminantStatement
import Definitions.hex_a3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier AlgebraicGeometry CategoryTheory
open Formalism.MainNotions.DIV.Cons (intO)
namespace GlobalTheory.PlaceBd
end GlobalTheory.PlaceBd
namespace GlobalTheory.PlaceBd
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier
section
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (fl : s.Flag) (k : s.Comp)
end
end GlobalTheory.PlaceBd


