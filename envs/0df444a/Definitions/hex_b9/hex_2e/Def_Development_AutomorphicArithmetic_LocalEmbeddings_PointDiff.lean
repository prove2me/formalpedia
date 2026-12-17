-- Prove2me | Definitions.hex_b9.hex_2e.Def_Development_AutomorphicArithmetic_LocalEmbeddings_PointDiff
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_PointDiff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:36:08.09965+00:00
-- url     : https://prove2.me/theorems/b92e7b86-142a-5f1e-b99a-47d05a57b5a9
-- title:
--   Point Diff
-- statement:
--   Definitions and structural lemmas for Point Diff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/PointDiff.lean

import Mathlib
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLawsOfSignature
import Definitions.hex_db.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatementOfDegreeTheorem
import Definitions.hex_f5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelExistsAfterBaseChange
import Definitions.hex_71.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionNeZeroAtNumberFieldPointStatement
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbAtSurj
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAbelianGaloisHost
import Definitions.hex_37.hex_c3.Def_Development_AutomorphicArithmetic_DivisorFrames_TangentFamiliesDistinctEmbeddingsIndependent
import Definitions.hex_b0.hex_e7.Def_Development_AutomorphicArithmetic_DivisorFrames_ArchimedeanSectionValuationBound
import Definitions.hex_6c.hex_24.Def_Development_AutomorphicArithmetic_DivisorFrames_ArchimedeanSectionOnComponent
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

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
namespace GlobalTheory.PointDiff
section Raise
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare GlobalTheory.LevelRaise
end Raise
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.FlatDegreeCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
def Diff {k : Type} [Field k] [NumberField k] (δ : ℝ) (t : SAB H (Sp k)) (τ τ' : E →+* k) (m m' : ℕ) : Prop :=
  ∀ r N r' N', IsEigData t τ m r N → IsEigData t τ' m' r' N' →
    (Function.support (r - r')).Finite ∧ EigenvectorLieDegree.adDeg (r - r') (N / N') = δ
end GlobalTheory.PointDiff
end


