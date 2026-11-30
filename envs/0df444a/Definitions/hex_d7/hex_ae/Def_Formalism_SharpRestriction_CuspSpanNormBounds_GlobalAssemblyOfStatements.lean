-- Prove2me | Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:03:04.482931+00:00
-- url     : https://prove2.me/theorems/d7ae4a10-31c4-4956-ac09-fb4322f3c482
-- title:
--   Global Assembly Of Statements
-- statement:
--   Definitions and structural lemmas for Global Assembly Of Statements, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GlobalAssemblyOfStatements.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.VanishingOnXAndXPlusGlobal
export Formalism.MainNotions.S.UnitaryVolumeMass (DefiniteComplementRank Lem1 Lem2 LatticeSpanEquality ThmA HyperplaneEquality ThmB)
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
abbrev Lt (D : D7) : Type := Submodule (𝓞 D.host.E) (hS D).V
abbrev Fl (D : D7) (T : ℕ) : Type := LFlag (hS D) D.R.rS ((T : ℕ) : D.host.E)
def adm1 (D : D7) : Prop :=
  S.UnitaryVolumeMass.stGlue D
def adm2 : Prop :=
  S.UnitaryVolumeMass.stBRhad
def adm3 (D : D7) : Prop :=
  S.UnitaryVolumeMass.stKron D
def Conclusion0 (D : D7) : Prop :=
  S.UnitaryVolumeMass.DefiniteComplementAllWords D
def Conclusion1 (D : D7) : Prop :=
  S.UnitaryVolumeMass.stLem1 D
def Conclusion2 (D : D7) : Prop :=
  S.UnitaryVolumeMass.stLem2 D
def PointsLemma (D : D7) : Prop :=
  S.UnitaryVolumeMass.HyperplaneRankAllWords D
def Conclusion4 (D : D7) : Prop :=
  S.UnitaryVolumeMass.stThmA D
def RelativePresentationLiterature (D : D7) : Prop :=
  S.UnitaryVolumeMass.DefiniteRankOneAllWords D
def PairsWithFiniteGroup (D : D7) : Prop :=
  S.UnitaryVolumeMass.stThmB D
def Conclusion5 (D : D7) : Prop := RelativePresentationLiterature D ∧ PairsWithFiniteGroup D
def TwistTheoremAtIndex (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (T' : ℕ) (Λ : Lt D) (F : Fl D (Tu D u)) (F' : Fl D T'),
    FixedHyp D Λ F → PrimeHyp D u T' → IsTerm Λ (gS D) F F' →
      ∀ τ : D.host.E →+* ℂ, 0 < (τ (Gval F F')).re ∧ (τ (Gval F F')).im = 0
def admitted (D : D7) : Prop := adm1 D ∧ adm2 ∧ adm3 D
def Conclusion₂ (D : D7) : Prop := Conclusion0 D ∧ Conclusion1 D ∧ Conclusion2 D ∧ PointsLemma D ∧ Conclusion4 D ∧ Conclusion5 D
def Stmt (D : D7) : Prop := admitted D → Conclusion₂ D
def HarishChandraFormulaStatement (D : D7) : Prop := Conclusion0 D
def IntegralityFromMetric (D : D7) : Prop := adm1 D → Conclusion0 D → Conclusion1 D
def HodgeTateFromSandwich (D : D7) : Prop := Conclusion2 D
def TowerRallisLemma (D : D7) : Prop := Conclusion0 D → PointsLemma D
def ThetaChernBoundOfLastLine (D : D7) : Prop := adm2 → Conclusion1 D → Conclusion2 D → PointsLemma D → Conclusion4 D
def GGFromIrreducibility (D : D7) : Prop := adm1 D → adm3 D → Conclusion0 D → Conclusion2 D → Conclusion5 D
section Fam
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
def admF1 : Prop := ∀ x (i : Fm.Ix x), adm1 (Fm.D x i)
def admF2 : Prop := adm2
def admF3 : Prop := ∀ x (i : Fm.Ix x), adm3 (Fm.D x i)
def FamilyLowestKTypeFormula : Prop := ∀ x (i : Fm.Ix x), Conclusion0 (Fm.D x i)
def ConclusionF1 : Prop := ∀ x (i : Fm.Ix x), Conclusion1 (Fm.D x i)
def ConclusionF2 : Prop := ∀ x (i : Fm.Ix x), Conclusion2 (Fm.D x i)
def ConclusionF3 : Prop := ∀ x (i : Fm.Ix x), PointsLemma (Fm.D x i)
def FamilyEstimateFour : Prop := ∀ x (i : Fm.Ix x), Conclusion4 (Fm.D x i)
def ConclusionF5 : Prop := ∀ x (i : Fm.Ix x), Conclusion5 (Fm.D x i)
def FamilyGlobalFormulaStatement : Prop := ∀ x (i : Fm.Ix x), TwistTheoremAtIndex (Fm.D x i)
def AdmF : Prop := admF1 Fm ∧ admF2 ∧ admF3 Fm
def ConclusionOnFamily : Prop := FamilyLowestKTypeFormula Fm ∧ ConclusionF1 Fm ∧ ConclusionF2 Fm ∧ ConclusionF3 Fm ∧ FamilyEstimateFour Fm ∧ ConclusionF5 Fm
def KudlaFamilyStatement : Prop := AdmF Fm → ConclusionOnFamily Fm
def FamilyFormulaStatement : Prop := FamilyLowestKTypeFormula Fm
def PeriodFamilyStatement : Prop := admF1 Fm → FamilyLowestKTypeFormula Fm → ConclusionF1 Fm
def DeterminantValueFamily : Prop := ConclusionF2 Fm
def FlatLineDegreeFamilyStatement : Prop := FamilyLowestKTypeFormula Fm → ConclusionF3 Fm
def LiftNormFamilyStatement : Prop := admF2 → ConclusionF1 Fm → ConclusionF2 Fm → ConclusionF3 Fm → FamilyEstimateFour Fm
def DegreeBoundFamilyStatement : Prop := admF1 Fm → admF3 Fm → FamilyLowestKTypeFormula Fm → ConclusionF2 Fm → ConclusionF5 Fm
end Fam
end Formalism.MainNotions.VanishingOnXAndXPlusGlobal
end


