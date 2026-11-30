-- Prove2me | solution 1 for GlobalTheory.ComplementCompare.isoBlock_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:19:36.870783+00:00
-- url     : https://prove2.me/submissions/13305df6-26c1-4977-a7cf-57609ad51b14

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationOverSumChar
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_e6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLinearEquivOfCharpolyEq
import Definitions.hex_bd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceCoefficientRing
import Theorems.hex_47.hex_9c.Thm_GlobalTheory_ComplementCompare_fracRep_eq
import Theorems.hex_d2.hex_41.Thm_GlobalTheory_ComplementCompare_sum_equivariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ComplementCompare
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions.N ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
namespace GlobalTheory.ComplementCompare
theorem _root_.solution (i : N.Loc) (r₀ : GE N →* GL (Fin R.nV) (N.O i)) (ρ : GE N →* GL (Fin R.r) (N.O i)) :
    BlockRepresentationsSemisimple.IsoBlock r₀ ρ (N.chi i) R.t ↔ RepresentationOverSumChar.SplitsAs N i r₀ ρ := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.trans (LinearEquiv.sumArrowLequivProdArrow _ _ _ _).symm, fun g u => ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
    refine (he g u).trans ?_
    refine Eq.trans ?_ (sum_equivariant ρ (N.chi i) R.t g _).symm
    rw [LinearEquiv.apply_symm_apply]
  · rintro ⟨e, he⟩
    refine ⟨e.trans (LinearEquiv.sumArrowLequivProdArrow _ _ _ _), fun g u => ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, fracRep_eq, he g u]
    exact sum_equivariant ρ (N.chi i) R.t g _
end GlobalTheory.ComplementCompare
