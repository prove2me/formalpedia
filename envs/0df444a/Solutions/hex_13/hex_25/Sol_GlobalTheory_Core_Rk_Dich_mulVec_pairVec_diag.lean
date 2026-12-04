-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Dich.mulVec_pairVec_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:28:44.516657+00:00
-- url     : https://prove2.me/submissions/9d90b99e-232e-43e8-8753-7f3464507aa6

import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecPairVecDiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Dich
open Matrix
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
namespace GlobalTheory.Core.Rk.Dich
theorem _root_.solution (M : Matrix (Fin (n + n)) (Fin (n + n)) A) (x : Fin n → A) :
    M *ᵥ pairVec finSumFinEquiv x x =
      pairVec finSumFinEquiv (leviMat finSumFinEquiv M *ᵥ x) (diagSnd M *ᵥ x) := by
  rw [mulVec_pairVec, leviMat, diagSnd, add_mulVec, add_mulVec]
end GlobalTheory.Core.Rk.Dich
