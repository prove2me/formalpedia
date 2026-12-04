-- Prove2me | Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeToLevelOfDvdTrueDGam
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeToLevelOfDvdTrueDGam
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:16:11.990705+00:00
-- url     : https://prove2.me/theorems/f61a5c81-4891-55dd-9ca8-c5c9bcaca0b4
-- title:
--   Prime To Level Of Dvd True DGam
-- statement:
--   Definitions and structural lemmas for Prime To Level Of Dvd True DGam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeToLevelOfDvdTrueDGam.lean

import Mathlib
import Definitions.hex_5a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimesLargeOfSizesUsed
import Definitions.hex_bc.hex_75.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_RationalRankMinkowski
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_a3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LandherrHasse
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DGamOnRecord
open Formalism.BasicNotions Formalism.MainNotions NumberField GlobalTheory.IndefiniteRowSideFullHecke.LatticeAutomorphismLcm GlobalTheory.DGamPrimeToLevel
open Formalism.L2.Col (Sp hStd autLat PosStar)
open Formalism.HermitianLatticesTheory (isom IsUnimodular)
open GlobalTheory.Mem.Col2 (DGam autOrd autO gamOrd gamRanks)
section Transport
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
  {V' : Type} [AddCommGroup V'] [Module E V'] [Module (𝓞 E) V'] [IsScalarTower (𝓞 E) E V']
end Transport
def trueDGam (D : D7) : ℕ := letI := D.host.cmStar; DGam D.host.E D.R
def ChainsCarryLcm (D : D7) : Prop := ∀ u μ, IsAutLcm D (D.chTw u μ).DGam
end GlobalTheory.DGamOnRecord
end


