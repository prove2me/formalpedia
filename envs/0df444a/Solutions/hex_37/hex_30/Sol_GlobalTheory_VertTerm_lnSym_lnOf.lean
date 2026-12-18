-- Prove2me | solution 1 for GlobalTheory.VertTerm.lnSym_lnOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T07:01:37.714725+00:00
-- url     : https://prove2.me/submissions/1c8a51d0-3f45-487d-bf52-0cef5afb21a8

import Mathlib
import Definitions.hex_02.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymOf
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_4b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousEvIdxQ
import Theorems.hex_96.hex_93.Thm_GlobalTheory_VertTerm_lnSym_rootLn
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VertTerm
open GlobalTheory.PairTerm GlobalTheory.TrivFlag
variable {D : D7} {A : Amb D} {N j : ℕ} (S : Sig A N j)
namespace GlobalTheory.VertTerm
theorem _root_.solution (Sx : Finset ℕ) (R : ℝ) (p : ℕ) (k : Idx D N) :
    lnSym (Function.update (ArIn.ind Sx) p (lnOf S k).1) (some R) (lnOf S k).2 = symOf S Sx R p k := by
  rcases k with q | ⟨b, k | k⟩
  · exact lnSym_rootLn S _ _ _
  · rfl
  · rfl
end GlobalTheory.VertTerm
