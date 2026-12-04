-- Prove2me | Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T04:42:56.217484+00:00
-- url     : https://prove2.me/theorems/64c1efc1-d1c8-57a3-9118-f795cbc41318
-- title:
--   Loc Orb Cut
-- statement:
--   Definitions and structural lemmas for Loc Orb Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbCut.lean

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.LocOrbCut
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
def FiniteIntegralOrbitSumFormula (M : Loc.Model F E) {m : ℕ} (a : Loc.Pt E (m + 1)) (c : M.Cls m) : Prop :=
  ∃ S : Finset (Set (Matrix (Fin (m + 1)) (Fin (m + 1)) E)),
    (∀ O ∈ S, IsZO M a O) ∧
    (∀ O, IsZO M a O → O ∉ S → ∀ xy, zAt a xy ∈ O → M.bbIntegrand a c xy * (wtZ M a O : ℂ) = 0) ∧
    ∀ g : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) E) → (Loc.IL (m + 1) → E) × (Loc.IN a → E),
      (∀ O ∈ S, zAt a (g O) ∈ O) → ∑ O ∈ S, M.bbIntegrand a c (g O) * (wtZ M a O : ℂ) = M.BB a c
section Orb
end Orb
section Core
variable [IsTopologicalRing E]
def zQ {m : ℕ} (R : Subring E) (a : Loc.Pt E (m + 1)) (q : Formalism.FourierDecayAlt.A5.Cos R (Formalism.MainNotions.LocalModelPeriodLattices.tr a)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
  (Formalism.FourierDecayAlt.A5.orbZ (Formalism.MainNotions.LocalModelPeriodLattices.tr a) (Formalism.FourierDecayAlt.A5.rep R q)).submatrix
    (finCongr (Formalism.MainNotions.LocalModelPeriodLattices.tr_sum a).symm) (finCongr (Formalism.MainNotions.LocalModelPeriodLattices.tr_sum a).symm)
def phQ {m : ℕ} (R : Subring E) (a : Loc.Pt E (m + 1)) (q : Formalism.FourierDecayAlt.A5.Cos R (Formalism.MainNotions.LocalModelPeriodLattices.tr a)) : E :=
  Formalism.DoubleCosetMeasures.sLow (((Formalism.FourierDecayAlt.A5.rep R q).1 : GL (Fin (Formalism.MainNotions.LocalModelPeriodLattices.tr a).1.sum) E) :
            Matrix (Fin (Formalism.MainNotions.LocalModelPeriodLattices.tr a).1.sum) (Fin (Formalism.MainNotions.LocalModelPeriodLattices.tr a).1.sum) E) +
    Formalism.DoubleCosetMeasures.sUp (((Formalism.FourierDecayAlt.A5.rep R q).2 : GL (Fin (Formalism.MainNotions.LocalModelPeriodLattices.tr a).1.sum) E) :
      Matrix (Fin (Formalism.MainNotions.LocalModelPeriodLattices.tr a).1.sum) (Fin (Formalism.MainNotions.LocalModelPeriodLattices.tr a).1.sum) E)
def valQ (M : Loc.Model F E) {m : ℕ} (a : Loc.Pt E (m + 1)) (c : M.Cls m)
    (q : Formalism.FourierDecayAlt.A5.Cos M.R (Formalism.MainNotions.LocalModelPeriodLattices.tr a)) : ℂ :=
  Formalism.MainNotions.LocalOrbitGerms.Cls.GG M c (zQ M.R a q) (phQ M.R a q)
end Core
section Assembly
variable [IsTopologicalRing E]
def OrbitMeasureCosetCount (M : Loc.Model F E) {m : ℕ} (a : Loc.Pt E (m + 1)) : Prop :=
  ∀ O, IsZO M a O →
    (Function.support (fun q : Formalism.FourierDecayAlt.A5.Cos M.R (Formalism.MainNotions.LocalModelPeriodLattices.tr a) =>
      if zQ M.R a q ∈ O then (1 : ℂ) else 0)).Finite ∧
    (wtZ M a O : ℂ) = ∑ᶠ q : Formalism.FourierDecayAlt.A5.Cos M.R (Formalism.MainNotions.LocalModelPeriodLattices.tr a), if zQ M.R a q ∈ O then (1 : ℂ) else 0
def IntegralOrbitOfCoset (M : Loc.Model F E) {m : ℕ} (a : Loc.Pt E (m + 1)) : Prop :=
  ∀ q : Formalism.FourierDecayAlt.A5.Cos M.R (Formalism.MainNotions.LocalModelPeriodLattices.tr a), (∀ i j, zQ M.R a q i j ∈ M.R) → IsZO M a (orbR M (zQ M.R a q))
def IntegrandConstantOnOrbit (M : Loc.Model F E) {m : ℕ} (a : Loc.Pt E (m + 1)) (c : M.Cls m) : Prop :=
  ∀ (q : Formalism.FourierDecayAlt.A5.Cos M.R (Formalism.MainNotions.LocalModelPeriodLattices.tr a)) xy, (∀ i j, zAt a xy i j ∈ M.R) →
    zQ M.R a q ∈ orbR M (zAt a xy) → valQ M a c q = M.bbIntegrand a c xy
end Assembly
section Wt
variable [IsTopologicalRing E]
end Wt
end Formalism.L2.SG.Pf.LocOrbCut


