-- Prove2me | solution 1 for GlobalTheory.ShFam.MuExp.quad_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:39:07.077514+00:00
-- url     : https://prove2.me/submissions/ff3eae6a-a777-4dba-82a9-5ccb3a68a71f

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_81.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramBoundedByHodgeStatement
import Definitions.hex_d7.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugatePointGramStatement
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open scoped Topology ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.MuExp
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
namespace GlobalTheory.ShFam.MuExp
theorem _root_.solution {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} (h : M.PosDef) (v : Fin m → ℂ) :
    0 ≤ (star v ⬝ᵥ M *ᵥ v).re :=
  h.posSemidef.re_dotProduct_nonneg v
end GlobalTheory.ShFam.MuExp
