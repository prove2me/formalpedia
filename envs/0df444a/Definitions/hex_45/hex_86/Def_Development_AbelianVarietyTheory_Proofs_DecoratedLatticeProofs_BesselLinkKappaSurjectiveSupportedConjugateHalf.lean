-- Prove2me | Definitions.hex_45.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLinkKappaSurjectiveSupportedConjugateHalf
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLinkKappaSurjectiveSupportedConjugateHalf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T02:58:38.538381+00:00
-- url     : https://prove2.me/theorems/4586708d-7a68-5e38-bf5d-99f9cb64e411
-- title:
--   Bessel Link Kappa Surjective Supported Conjugate Half
-- statement:
--   Definitions and structural lemmas for Bessel Link Kappa Surjective Supported Conjugate Half, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselLinkKappaSurjectiveSupportedConjugateHalf.lean

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_e1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawCombinationsOperatorDatum
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LinkKapInv
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule (ofAdj starAdj)
variable {D : D7}
def tauPlus {ρ : ℕ} {B : BesLev D ρ} {L' : HSp D} {ζ' : Fin L'.rank → D.host.E} (_l : Link B L' ζ') :
    Matrix (Fin L'.rank) (Fin B.L.rank) D.host.E := fun i j => -(B.ζ j)⁻¹ * ζ' i
end GlobalTheory.LinkKapInv


