-- Prove2me | Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T17:46:12.362281+00:00
-- url     : https://prove2.me/theorems/a4eb5ea6-136c-5e97-a3aa-387544945416
-- title:
--   Cut JABStar
-- statement:
--   Definitions and structural lemmas for Cut JABStar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
def evD (q : Qp P.r P.TT) : (DQ P).R →+* ℂ := evq q
def cjD (β : (DQ P).R) : (DQ P).R := cj β
def FE (w : (DQ P).Pr) : Prop :=
  ∃ (β : (DQ P).R) (C : ℝ), w = (DQ P).fnP β (cjD P β) ∧ ∀ q, ‖evD P q β‖ ≤ C
def FM (a : A P (DQ P)) : Prop := ∀ π π', FE P (a π π')
section gens
variable {P} {L : LevelData (A P (DQ P)) P.r}
end gens
def βD : (DQ P).R :=
  (∏ l, (DQ P).x (M.vc l)) * (DQ P).x M.vz * ((DQ P).inv ((DQ P).x M.vzb) * ∏ l, (DQ P).inv ((DQ P).x (M.vcb l)))
def βDb : (DQ P).R :=
  (∏ l, (DQ P).x (M.vcb l)) * (DQ P).x M.vzb * ((DQ P).inv ((DQ P).x M.vz) * ∏ l, (DQ P).inv ((DQ P).x (M.vc l)))
def βR : (DQ P).R := (∏ l, (DQ P).x (M.vcb l)) * ∏ l, (DQ P).inv ((DQ P).x (M.vc l))
def βRb : (DQ P).R := (∏ l, (DQ P).x (M.vc l)) * ∏ l, (DQ P).inv ((DQ P).x (M.vcb l))
section vals
variable {P}
end vals
section mem
variable {P} {L : LevelData (A P (DQ P)) P.r}
end mem
end
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
namespace Formalism.FourierDecayAlt.P.CutMP.JA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA BStar
end Formalism.FourierDecayAlt.P.CutMP.JA


