-- Prove2me | Definitions.hex_89.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordActionLetterSiteApply
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordActionLetterSiteApply
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:36:22.77093+00:00
-- url     : https://prove2.me/theorems/89095b0c-90df-535b-8f4a-05bcda47b2bd
-- title:
--   Word Action Letter Site Apply
-- statement:
--   Definitions and structural lemmas for Word Action Letter Site Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
set_option linter.unusedSimpArgs false
noncomputable section
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
def row (κ : ℂ) (pl : Bool) (Y : ℂ) (A B : ℂ → E) (s : Fin 2) : ℂ → E := fun τ =>
  if s = 0 then
    (if pl then (Y + κ) • A τ + τ • PBP.dz A τ - τ • B τ
     else (conj Y - κ) • A τ - conj τ • PBP.dzb A τ - conj τ • B τ)
  else (if pl then τ⁻¹ • A τ else (conj τ)⁻¹ • A τ)
section slots
variable {S : Type} [Fintype S] [DecidableEq S]
def rawA (κ : ℂ) (l : Wd.Letter ℂ S) (x : Wd.Ix S → ℂ → E) : Wd.Ix S → ℂ → E := fun e =>
  row κ l.plus l.pt (x (Function.update e l.intersection_update_fsHerm_neg_one 0)) (x (Function.update e l.intersection_update_fsHerm_neg_one 1)) (e l.intersection_update_fsHerm_neg_one)
def rawBT (κ : ℂ) : List (Wd.Letter ℂ S) → (Wd.Ix S → ℂ → E) → Wd.Ix S → ℂ → E
  | [], x => x
  | l :: w, x => rawA κ l (rawBT κ w x)
end slots
section positions2
variable {S : Type} [Fintype S] [DecidableEq S]
section pr
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end pr
end positions2
section succ
end succ
end Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf


