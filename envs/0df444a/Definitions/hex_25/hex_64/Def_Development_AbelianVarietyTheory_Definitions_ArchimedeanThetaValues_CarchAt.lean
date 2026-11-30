-- Prove2me | Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
-- name    : Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:54:34.180743+00:00
-- url     : https://prove2.me/theorems/25644563-029f-582d-90d8-de43d3a4e3d9
-- title:
--   Carch At
-- statement:
--   Definitions and structural lemmas for Carch At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/CarchAt.lean

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_9a.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumStatement
import Definitions.hex_2e.hex_40.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridge
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_1c.hex_71.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CoeffMemOfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArcCM
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM
variable {D : D7}
def nAt (D : D7) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ) : ℕ :=
  nQ D.host.E D.R.r (D.host.g 0 * D.host.g 1) (discr D.host.E).natAbs (Ideal.absNorm D.host.ccK)
    (WeightFamilies.c1 D CR Tt cc j) (ka.size + D.R.r)
def LaAt (D : D7) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ) : ℝ :=
  LaQ D.host.E D.R.r (D.R.sigW j).2 (D.host.g 0 * D.host.g 1) (discr D.host.E).natAbs (Ideal.absNorm D.host.ccK)
    (WeightFamilies.c1 D CR Tt cc j) (ka.size + D.R.r)
def FamQ (T : Core D) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ) (K₁ : Type) [Field K₁] [NumberField K₁]
    [Algebra T.Q.c.F K₁] (d : GlobalTheory.ArcQ.ArcDatum (T.Q.Xo j) T.Q.c K₁) : Prop :=
  Fam (nAt D j ka CR Tt cc) (LaAt D j ka CR Tt cc) (WeightFamilies.c1 D CR Tt cc j) d
def KillQ {T : Core D} (h : LawsCore T) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ) : Prop :=
  ∀ (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra T.Q.c.F K₁] (d : GlobalTheory.ArcQ.ArcDatum (T.Q.Xo j) T.Q.c K₁),
    FamQ T j ka CR Tt cc K₁ d →
      ∀ F : (recB h).Cusp j ka, F ∈ WeightFamilies.MggK (recB h) CR Tt cc j ka → cfOf d.yF d.μ d.jj F.1 = 0
def DetectQ {T : Core D} (h : LawsCore T) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ) : Prop :=
  ∀ F : (recB h).Cusp j ka,
    (∀ (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra T.Q.c.F K₁] (d : GlobalTheory.ArcQ.ArcDatum (T.Q.Xo j) T.Q.c K₁),
      FamQ T j ka CR Tt cc K₁ d → cfOf d.yF d.μ d.jj F.1 = 0) → F ∈ WeightFamilies.MggK (recB h) CR Tt cc j ka
def CarchAt (D : D7) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ) : ℝ :=
  4 * Real.pi + archP D.host.E D.R.r (LaAt D j ka CR Tt cc) (WeightFamilies.c1 D CR Tt cc j) * ka.size
def BdegAt (large₂ : SizeData₂ D) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ) : ℝ :=
  (pDeg large₂.logOm + (1 / 2) * Real.log (LaAt D j ka CR Tt cc)) * ka.size
def RoomAt (large₂ : SizeData₂ D) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Tt cc C A : ℝ) : Prop :=
  CarchAt D j ka CR Tt cc ≤ WeightFamilies.PPv D large₂ C A * ka.size ∧ BdegAt large₂ j ka CR Tt cc ≤ WeightFamilies.PPv D large₂ C A * ka.size ∧
    Real.log |((discr D.host.E : ℤ) : ℝ)| + Real.log (nAt D j ka CR Tt cc) ≤ WeightFamilies.PPv D large₂ C A
end GlobalTheory.ArcCM


