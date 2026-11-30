-- Prove2me | solution 1 for GlobalTheory.SplitDetermines.spehLoc_unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:27:01.657314+00:00
-- url     : https://prove2.me/submissions/ba148178-acf6-4cae-aa55-db10e2808dd3

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitBCOfGalIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitDetermines
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace GlobalTheory.SplitDetermines
theorem _root_.solution (p : Part A.CG) (w : PlE H) (h : A.unr (A.locG p.π w)) : A.unr (spehLoc N A p w) := by
  unfold spehLoc
  induction List.range p.d with
  | nil => exact A.lpZero_unr w
  | cons k l ih => exact (A.unr_sum _ _).2 ⟨(A.unr_tw _ _).2 h, ih⟩
end GlobalTheory.SplitDetermines
