-- Prove2me | Definitions.hex_6a.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealPf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:35:53.529345+00:00
-- url     : https://prove2.me/theorems/6a08750a-0f66-59d6-bd0c-f01de8e01a1e
-- title:
--   Nc Real Pf
-- statement:
--   Definitions and structural lemmas for Nc Real Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealPf.lean

import Mathlib
import Definitions.hex_55.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcReal
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.NcReal
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {D : D7} (X : HidaSetting D)
section Steps
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf.WFL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.MainNotions.S Matrix
variable {k r : ℕ}
def refN (ε : Fin (2 * r + k + 1) → Bool) (e f : Fin r → Fin (2 * r + k + 1) → ℂ) (wf : Fin k → Fin (2 * r + k + 1) → ℂ)
    (z0 : Fin (2 * r + k + 1) → ℂ) : Measure (Formalism.REAL.UJ ε) :=
  Measure.comap (cM (ε := ε) (Qi ε e f wf z0) (Qm e f wf z0)) (Formalism.MainNotions.S.haarLie (Nset k r) 1)
def HLoc {n r' : ℕ} (ε : Fin n → Bool) (e f : Fin r' → Fin n → ℂ) (z : Fin n → ℂ) : Set (Formalism.REAL.UJ ε) :=
  {s | (∀ a, uMat s *ᵥ e a = e a ∧ uMat s *ᵥ f a = f a) ∧ uMat s *ᵥ z = z}
def muSL {n : ℕ} {ε : Fin n → Bool} (μH μN : Measure (Formalism.REAL.UJ ε)) : Measure (Formalism.REAL.UJ ε) :=
  (μN.prod μH).map fun p => p.1 * p.2
def JacLocX : Prop :=
  ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (e f : Fin r → Fin (2 * r + k + 1) → ℂ)
    (wf : Fin k → Fin (2 * r + k + 1) → ℂ) (z0 zB zB' : Fin (2 * r + k + 1) → ℂ),
    IsFrameJ ε e f wf z0 → 1 ≤ k → inWb k r zB → inWb k r zB' → 0 < Tz k r zB → 0 < Tz k r zB' →
    Formalism.MainNotions.S.Gauge.GaugeDens ε →
    ∀ μH μH' : Measure (Formalism.REAL.UJ ε), IsLocHaar (HLoc ε e f (Qm e f wf z0 *ᵥ zB)) μH →
      IsLocHaar (HLoc ε e f (Qm e f wf z0 *ᵥ zB')) μH' →
    ∀ a a' : ℝ, 0 < a → 0 < a' → μH Set.univ = ENNReal.ofReal a → μH' Set.univ = ENNReal.ofReal a' →
    ∀ κ : ℝ, 0 < κ →
    ∀ h, IsSecLoc ε 1 e (Qm e f wf z0 *ᵥ zB) (Qm e f wf z0 *ᵥ zB') (Tz k r zB) (Tz k r zB') h →
      DisintLoc ε k (Tz k r zB) (Tz k r zB') (muSL μH (ENNReal.ofReal κ • refN ε e f wf z0))
        (muSL μH' (ENNReal.ofReal κ • refN ε e f wf z0)) h
        (Formalism.MainNotions.S.Gauge.gaugeU ε * Formalism.MainNotions.S.UnitaryVolumeMass.volU k ^ 2 /
          ((Tz k r zB * Tz k r zB') ^ k * Formalism.MainNotions.S.UnitaryVolumeMass.volU (k - 1) * a * a' * κ ^ 2))
end Steps
section StepsX
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.MainNotions.S Matrix
variable {D : D7} (X : HidaSetting D)
def eV (v : NumberField.InfinitePlace X.B.I.F) : Fin D.R.rS → Fin X.B.I.n → ℂ := fun a => rv X.B.I v (X.eR a)
def ProdExact : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word)
    (μN μN' μH μH' : ∀ v : NumberField.InfinitePlace X.B.I.F, Measure (Formalism.REAL.UJ (X.B.I.ε v)))
    (C : NumberField.InfinitePlace X.B.I.F → ℝ),
    (∀ v, SigmaFinite (μN v)) → (∀ v, SigmaFinite (μN' v)) → (∀ v, SigmaFinite (μH v)) → (∀ v, SigmaFinite (μH' v)) →
    (∀ v, 0 < C v) →
    X.muN u = Measure.pi μN → X.muN u' = Measure.pi μN' → X.muH u = Measure.pi μH → X.muH u' = Measure.pi μH' →
    (∀ v h, IsSecLoc (X.B.I.ε v) 1 (eV X v) (rv X.B.I v (X.zR u)) (rv X.B.I v (X.zR u')) (Tw u) (Tw u') h →
      DisintLoc (X.B.I.ε v) D.R.k (Tw u) (Tw u') (muSL (μH v) (μN v)) (muSL (μH' v) (μN' v)) h (C v)) →
    Disint X u u' 1 (∏ v, C v)
def AprimeInf : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
    (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ),
    Formalism.L2.SG.TypedSets.HypX X hb FdN FdN' u u' → Formalism.L2.SG.MassDataConc.MeasCompatψ X ψ → Formalism.L2.SG.LocVol.IsStdChar ψ →
    (∀ v, Formalism.MainNotions.S.Gauge.GaugeDens (X.B.I.ε v)) →
    ∀ hT a', 0 < a' → AinfClause X ψ u' hT a' →
      a' = Formalism.MainNotions.S.AutInst.gaugeU X.B.I * Formalism.MainNotions.S.UnitaryVolumeMass.volU D.R.k ^ Fintype.card (NumberField.InfinitePlace X.B.I.F) *
        Tw u' ^ (-((D.R.k * Fintype.card (NumberField.InfinitePlace X.B.I.F) : ℕ) : ℤ)) / (X.muH u' Set.univ).toReal
end StepsX
section Reduction
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.MainNotions.S Matrix
def PlaceData {D : D7} (X : HidaSetting D) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word) : Prop :=
  ∃ (μN μN' μH μH' : ∀ v : NumberField.InfinitePlace X.B.I.F, Measure (Formalism.REAL.UJ (X.B.I.ε v)))
    (a a' κ κ' : NumberField.InfinitePlace X.B.I.F → ℝ) (cN cN' : ℝ),
    (∀ v, SigmaFinite (μN v)) ∧ (∀ v, SigmaFinite (μN' v)) ∧ (∀ v, SigmaFinite (μH v)) ∧ (∀ v, SigmaFinite (μH' v)) ∧
    (∀ v, 0 < a v ∧ 0 < a' v ∧ 0 < κ v ∧ 0 < κ' v) ∧
    X.muN u = Measure.pi μN ∧ X.muN u' = Measure.pi μN' ∧ X.muH u = Measure.pi μH ∧ X.muH u' = Measure.pi μH' ∧
    (∀ v, μH v Set.univ = ENNReal.ofReal (a v)) ∧ (∀ v, μH' v Set.univ = ENNReal.ofReal (a' v)) ∧
    (∀ v h, IsSecLoc (X.B.I.ε v) 1 (eV X v) (rv X.B.I v (X.zR u)) (rv X.B.I v (X.zR u')) (Tw u) (Tw u') h →
      DisintLoc (X.B.I.ε v) D.R.k (Tw u) (Tw u') (muSL (μH v) (μN v)) (muSL (μH' v) (μN' v)) h
        (Formalism.MainNotions.S.Gauge.gaugeU (X.B.I.ε v) * Formalism.MainNotions.S.UnitaryVolumeMass.volU D.R.k ^ 2 /
          ((Tw u * Tw u') ^ D.R.k * Formalism.MainNotions.S.UnitaryVolumeMass.volU (D.R.k - 1) * a v * a' v * (κ v * κ' v)))) ∧
    (X.muN u FdN).toReal = (∏ v, κ v) * cN ∧ (X.muN u' FdN').toReal = (∏ v, κ' v) * cN' ∧
    cN * cN' = |(NumberField.discr X.B.I.F : ℝ)| ^ eDF D.R.k D.R.rS
def PlaceSplit : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
    (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ),
    Formalism.L2.SG.TypedSets.HypX X hb FdN FdN' u u' → Formalism.L2.SG.MassDataConc.MeasCompatψ X ψ → Formalism.L2.SG.LocVol.IsStdChar ψ →
    (∀ v, Formalism.MainNotions.S.Gauge.GaugeDens (X.B.I.ε v)) → PlaceData X FdN FdN' u u'
end Reduction
end Formalism.L2.SG.Pf.NcReal


