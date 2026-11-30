-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.W4.sites_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:25:38.238325+00:00
-- url     : https://prove2.me/submissions/9f9aa042-bc3a-4665-a86b-29da72b04aef

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Definitions.hex_5c.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairOperatorCommute
import Definitions.hex_ef.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMatrixTransferConjTransposeCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4c.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatrixUnitZeroZeroEqInsert
import Theorems.hex_a4.hex_b5.Thm_Formalism_FourierDecayAlt_P5_HerA_hol_comm_hol
import Theorems.hex_7e.hex_c8.Thm_Formalism_FourierDecayAlt_P5_HerA_hol_comm_star
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a7.hex_a4.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_cbi
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci
import Theorems.hex_7d.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.W4
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.Fr4
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.W4
theorem _root_.solution (L : LevelData A r) (hp : ∀ l, star (L.p l) = -L.pb l) (hc : ∀ l, star (L.c l) = L.cb l)
    (hci : ∀ l, star (L.ci l) = L.cbi l) {i j : Fin r} (hij : i ≠ j) : SitesCommute (sit L i) (sit L j) := by
  intro x hx y hy
  change x ∈ hol (sit L i) ∨ star x ∈ hol (sit L i) at hx
  change y ∈ hol (sit L j) ∨ star y ∈ hol (sit L j) at hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact P5.HerA.hol_comm_hol L hij x hx y hy
  · have := P5.HerA.hol_comm_star L hp hc hci i j x hx _ hy
    rwa [star_star] at this
  · have := P5.HerA.hol_comm_star L hp hc hci j i y hy _ hx
    rw [star_star] at this
    exact this.symm
  · have := (P5.HerA.hol_comm_hol L hij _ hx _ hy).star_star
    rwa [star_star, star_star] at this
end Formalism.FourierDecayAlt.P.TLA.W4
