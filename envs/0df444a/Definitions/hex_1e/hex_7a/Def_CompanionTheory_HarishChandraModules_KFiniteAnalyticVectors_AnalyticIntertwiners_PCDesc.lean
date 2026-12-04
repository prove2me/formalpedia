-- Prove2me | Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
-- name    : CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:31:39.767035+00:00
-- url     : https://prove2.me/theorems/1e7aedc4-997f-5ae3-a62a-3339a301e70d
-- title:
--   PCDesc
-- statement:
--   Definitions and structural lemmas for PCDesc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/PCDesc.lean

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_8c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurveA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_d6.hex_44.Thm_Formalism_FourierDecayAlt_P_Qx5_VecRel_cov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
namespace CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH (GrpData URep GKMod)
section Reindex
variable {p q : ℕ}
def ixC (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) : Formalism.BasicNotions.TH.Mat p q :=
  Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm g
end Reindex
section Cover
variable {p q : ℕ} (T : GrpData p q)
abbrev covC (x : T.G) : Formalism.BasicNotions.TH.Mat p q := ((T.cov x : GL _ ℂ) : Formalism.BasicNotions.TH.Mat p q)
end Cover
section Twist
variable {p q : ℕ} {T : GrpData p q} (πU : URep T)
def liftC (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) : T.G :=
  open Classical in if h : ∃ x : T.G, rx (covC T x) = g then h.choose else 1
def sigC (j : ℕ) (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) : πU.H →L[ℂ] πU.H :=
  open Classical in
  if ∃ x : T.G, rx (covC T x) = g then ((((T.sq (liftC g) : ℂˣ) : ℂ))⁻¹ ^ j) • πU.π (liftC g) else 0
end Twist
section Blocks
variable {p q : ℕ}
def sgnC : Formalism.BasicNotions.TH.Ix p q → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)
end Blocks
end CompanionTheory.D.gk.HC


