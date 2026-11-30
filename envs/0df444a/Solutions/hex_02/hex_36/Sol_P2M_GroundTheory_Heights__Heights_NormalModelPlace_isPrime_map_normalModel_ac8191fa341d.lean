-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NormalModelPlace_isPrime_map_normalModel_ac8191fa341d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:30:21.111231+00:00
-- url     : https://prove2.me/submissions/74a36efd-3e4c-4fc4-b5d1-1d0b97c15210

import Mathlib
import Definitions.hex_b6.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelPlace
import Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace
import Theorems.hex_f3.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_normalModel_le_ker_8d57a5b36c69

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NormalModelPlace
variable {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} (M : IndefiniteRowSideFullHecke.ComplexSets.NormalModel J) (w : Fin n ⊕ Fin M.m → ℂ)
namespace GroundTheory.Heights₂.Heights.NormalModelPlace
theorem _root_.solution (hw : w ∈ IndefiniteRowSideFullHecke.ComplexSets.zeroSetIn M.ideal) :
    (M.ideal.map (algebraMap (MvPolynomial (Fin n ⊕ Fin M.m) ℂ)
      (Localization.AtPrime (RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ))))).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint
    (RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ)).primeCompl _ _ M.isPrime
    (Set.disjoint_left.2 fun _ ha hJ => (Ideal.mem_primeCompl_iff.1 ha) (normalModel_le_ker M w hw hJ))
end GroundTheory.Heights₂.Heights.NormalModelPlace
