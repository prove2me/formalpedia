-- Prove2me | solution 1 for GlobalTheory.ArLieBase.split_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:49:51.241485+00:00
-- url     : https://prove2.me/submissions/59e060ae-7abb-4a60-b935-b917617cfc54

import Mathlib
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_20.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsion
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_bd.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliTangentFrameBaseChange
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArLieBase
namespace GlobalTheory.ArLieBase
theorem _root_.solution {K : Type} [CommRing K] {g r : ℕ} {Nk nk : K} (hn : nk * Nk = 1)
    {V : Matrix (Fin g) (Fin r) K} {Hi : Matrix (Fin r) (Fin g) K} (S2 : Hi * V = Nk • 1) (a : Fin r → K) :
    nk • Hi.mulVec (V.mulVec a) = a := by
  rw [Matrix.mulVec_mulVec, S2, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, hn, one_smul]
end GlobalTheory.ArLieBase
