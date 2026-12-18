-- Prove2me | Definitions.hex_84.hex_e6.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CovCmpMain
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_CovCmpMain
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T07:06:42.817275+00:00
-- url     : https://prove2.me/theorems/84e64f9a-798d-5840-bd85-bca8735260fc
-- title:
--   Cov Cmp Main
-- statement:
--   Definitions and structural lemmas for Cov Cmp Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CovCmpMain.lean

import Mathlib
import Definitions.hex_02.hex_ac.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CovCmp
import Definitions.hex_c7.hex_c8.Def_Development_AutomorphicArithmetic_DivisorFrames_PullbackDegreeOfLineBundles
import Definitions.hex_9e.hex_e8.Def_Development_AutomorphicArithmetic_DivisorFrames_PullbackDegreeGenericResidue
import Definitions.hex_ea.hex_68.Def_Development_AutomorphicArithmetic_DivisorFrames_ComparisonOfLineBundleSections
import Definitions.hex_d9.hex_f9.Def_Development_AutomorphicArithmetic_DivisorFrames_NormalModelComplexCompatAlt
import Definitions.hex_26.hex_9e.Def_Development_AutomorphicArithmetic_DivisorFrames_PdegEqOfIsDeg
import Definitions.hex_78.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementCovers
import Definitions.hex_17.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegree
import Definitions.hex_cd.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeModLProjectiveStatement
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_06.hex_52.Thm_GlobalTheory_LocM_Diag_isLocallyNoetherian
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_4e.hex_c0.Thm_P2M_GlobalTheory_ShFam_Descent_Comparison__comb_d2b71234ad24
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.VertForm
open scoped Classical
namespace GlobalTheory.CovCmp
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
def vsum (V : Mean4O.Cover Y) (v : HeightOneSpectrum (𝓞 F)) (p : ℕ) [Fact p.Prime] {d : ℕ} (N : Fin d → LB V.X)
    {M : LB V.X} (hM : M.IsLB) {r : M.ι → V.X.functionFieldˣ} (hr : IsRatSec M r) : ℝ :=
  ∑ᶠ η : V.X, if (V.p η).asIdeal = v.asIdeal then
    (((haveI := V.ar.isLocallyNoetherian; (divOfRatSec hM hr).mult η) * pdeg p N η : ℤ) : ℝ) else 0
end GlobalTheory.CovCmp
end


