-- Prove2me | solution 1 for GlobalTheory.CosetOrth.Pairing.degree_lower_bound_of_rank_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:35:54.803478+00:00
-- url     : https://prove2.me/submissions/1699f9c0-6783-44d0-a559-260a80a57a51

import Mathlib
import Definitions.hex_6f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IpEqZeroOfHeisEigen
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharTraceUnitBlockTrivialOfMoves
import Theorems.hex_56.hex_69.Thm_GlobalTheory_CosetOrth_Pairing_units_mul_relation_rearrange_commRing
import Theorems.hex_ff.hex_28.Thm_GlobalTheory_CosetOrth_Pairing_addChar_linearMap_neg_add_eq_one
import Theorems.hex_8f.hex_21.Thm_GlobalTheory_CosetOrth_Pairing_single_eq_mul_one
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory.SqTop (modT)
open GlobalTheory.BottomIPData (sfB)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl Lat IsFockVec IsSphOff volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip)
open GlobalTheory.Core.Rk.IP (openOff integrand wcoef)
open GlobalTheory.StdLoc (glVol blockIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.NormRatio
open scoped nonZeroDivisors
open GlobalTheory.CosetOrth
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CosetOrth GlobalTheory.CosetOrth.Pairing
variable {D : D7}
namespace GlobalTheory.CosetOrth.Pairing
theorem _root_.solution {R M : Type} [CommRing R] [CommRing M] [Algebra R M] (ψ : AddChar R ℂ) {n : ℕ} (x y s : M) (i j : Fin n)
    (N : Matrix (Fin n) (Fin n) M)
    (h : ψ (Algebra.trace R M (x * -(y * (Pi.single i s : Fin n → M) j))) = ψ (Algebra.trace R M (x * -(y * (s * N i j))))) :
    ψ (Algebra.trace R M (x * (y * (s * (1 - N) i j)))) = 1 := by
  rw [single_eq_mul_one] at h
  rw [Matrix.sub_apply, units_mul_relation_rearrange_commRing]
  exact addChar_linearMap_neg_add_eq_one ψ _ _ _ h
end GlobalTheory.CosetOrth.Pairing
