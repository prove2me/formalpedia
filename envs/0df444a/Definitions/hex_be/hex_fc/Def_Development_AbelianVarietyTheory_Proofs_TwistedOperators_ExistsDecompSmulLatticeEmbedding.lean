-- Prove2me | Definitions.hex_be.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompSmulLatticeEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompSmulLatticeEmbedding
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:29:49.38732+00:00
-- url     : https://prove2.me/theorems/befc9b52-43cf-52c8-9a6c-13e2a1212166
-- title:
--   Exists Decomp Smul Lattice Embedding
-- statement:
--   Definitions and structural lemmas for Exists Decomp Smul Lattice Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDecompSmulLatticeEmbedding.lean

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrime
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.UnitaryEmbeddingLattice
variable {D : D7} {Y V : HSp D}
local notation "inc" => Formalism.UG.inclE (F := D.host.F) (E := D.host.E) (Formalism.L2.Herm.Af D.host.F)
def phiRow (d : HermitianOrthogonalExtensionData Y V 1 1) : Matrix (Fin 1) (Fin V.rank) D.host.E :=
  Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) d.a * V.gram
end GlobalTheory.UnitaryEmbeddingLattice
namespace GlobalTheory.UnitaryEmbeddingLattice
variable {D : D7} {Y V : HSp D}
local notation "inc" => Formalism.UG.inclE (F := D.host.F) (E := D.host.E) (Formalism.L2.Herm.Af D.host.F)
def qLin (d : HermitianOrthogonalExtensionData Y V 1 1) : (Fin V.rank → D.host.E) →ₗ[𝓞 D.host.E] (Fin Y.rank → D.host.E) where
  toFun v := GlobalTheory.UnitaryEmbeddingProperties.qM d *ᵥ v
  map_add' := Matrix.mulVec_add _
  map_smul' r v := Matrix.mulVec_smul _ r v
def phiLin (d : HermitianOrthogonalExtensionData Y V 1 1) : (Fin V.rank → D.host.E) →ₗ[𝓞 D.host.E] D.host.E where
  toFun v := (phiRow d *ᵥ v) 0
  map_add' v w := by rw [Matrix.mulVec_add]; rfl
  map_smul' r v := by rw [Matrix.mulVec_smul]; rfl
end GlobalTheory.UnitaryEmbeddingLattice


