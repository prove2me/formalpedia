-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.blockPoly_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:29:30.15836+00:00
-- url     : https://prove2.me/submissions/7a05548f-3eab-4184-ac30-f80edd464147

import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Definitions.hex_c4.hex_ef.Def_Formalism_AdmissibleDesigns_DesignOfAdmittedObjects
import Definitions.hex_e7.hex_75.Def_Formalism_AdmissibleDesigns_DesignNormalizedOfAdmitted
import Theorems.hex_96.hex_ba.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_blockPoly_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Matrix Formalism.RepresentationBoundsCohomology.ringDataObjects Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.MainNotions.N
  Formalism.MainNotions.N.RepresentationBoundsCohomology Formalism.MainNotions.N.RepresentationBoundsCohomology.J8
variable {K : Type} [CommRing K] {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution (P Q e a : Matrix n n K) (h1 : P * Q = 1) :
    blockPoly (P * e * Q) (P * a * Q) = blockPoly e a := by
  rw [blockPoly_eq, blockPoly_eq]
  have hm : ∀ M N : Matrix n n K, (M * N).map (Polynomial.C (R := K)) =
      M.map (Polynomial.C (R := K)) * N.map (Polynomial.C (R := K)) :=
    fun M N => Matrix.map_mul
  have h1' : P.map (Polynomial.C (R := K)) * Q.map (Polynomial.C (R := K)) = 1 := by
    rw [← hm, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  set P' := P.map (Polynomial.C (R := K))
  set Q' := Q.map (Polynomial.C (R := K))
  have e1 : (Polynomial.X : Polynomial K) • (P' * e.map Polynomial.C * Q') - P' * a.map Polynomial.C * Q' + 1 -
      P' * e.map Polynomial.C * Q' =
      P' * ((Polynomial.X : Polynomial K) • e.map Polynomial.C - a.map Polynomial.C + 1 - e.map Polynomial.C) * Q' := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_one, h1', Matrix.mul_smul, Matrix.smul_mul]
  rw [hm, hm, hm, hm, e1, Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det P'), mul_assoc,
    ← Matrix.det_mul, h1', Matrix.det_one, mul_one]
end Formalism.MainNotions.N.K.Norm
