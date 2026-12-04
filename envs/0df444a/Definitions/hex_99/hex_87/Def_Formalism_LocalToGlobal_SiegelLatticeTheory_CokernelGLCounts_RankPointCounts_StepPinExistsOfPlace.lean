-- Prove2me | Definitions.hex_99.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepPinExistsOfPlace
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepPinExistsOfPlace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T16:01:27.756765+00:00
-- url     : https://prove2.me/theorems/9987a793-236c-5d0d-bb2c-0fc8c23a47af
-- title:
--   Step Pin Exists Of Place
-- statement:
--   Definitions and structural lemmas for Step Pin Exists Of Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StepPinExistsOfPlace.lean

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FlagExtensionRegularity
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
import Definitions.hex_01.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_WeilIndicatorMeasures_MeasurableUnitMulIndicator
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_d8.hex_57.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_NinfG_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
namespace Formalism.L2.SG.NGPin
section Gen
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
def haarOn (H : Subgroup G) (hH : IsClosed (H : Set G)) : Measure G :=
  have : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  (Measure.haar : Measure H).map Subtype.val
end Gen
section St
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
theorem ninf_eq (u : D.what₂.Word) : (ProductExactness.NinfG X u : Set X.B.I.Ginf) = X.NinfU u := ProductExactness.NinfG_coe X u
theorem mem_ninfG {u : D.what₂.Word} {y : X.B.I.Ginf} : y ∈ ProductExactness.NinfG X u ↔ y ∈ X.NinfU u := by
  rw [← SetLike.mem_coe, ninf_eq X u]
def StG (u u' : D.what₂.Word) (γ : X.B.I.Ginf) : Subgroup X.B.I.Ginf where
  carrier := StInf X u u' γ
  one_mem' := ⟨mem_ninfG X |>.1 (ProductExactness.NinfG X u).one_mem, by
    have := mem_ninfG X |>.1 (ProductExactness.NinfG X u').one_mem
    have e : γ⁻¹ * 1 * γ = 1 := by group
    show γ⁻¹ * 1 * γ ∈ X.NinfU u'
    rw [e]; exact this⟩
  mul_mem' := fun {a b} ha hb => ⟨mem_ninfG X |>.1 ((ProductExactness.NinfG X u).mul_mem (mem_ninfG X |>.2 ha.1)
      (mem_ninfG X |>.2 hb.1)), by
    have := mem_ninfG X |>.1 ((ProductExactness.NinfG X u').mul_mem (mem_ninfG X |>.2 ha.2) (mem_ninfG X |>.2 hb.2))
    have e : γ⁻¹ * (a * b) * γ = (γ⁻¹ * a * γ) * (γ⁻¹ * b * γ) := by group
    show γ⁻¹ * (a * b) * γ ∈ X.NinfU u'
    rw [e]; exact this⟩
  inv_mem' := fun {a} ha => ⟨mem_ninfG X |>.1 ((ProductExactness.NinfG X u).inv_mem (mem_ninfG X |>.2 ha.1)), by
    have := mem_ninfG X |>.1 ((ProductExactness.NinfG X u').inv_mem (mem_ninfG X |>.2 ha.2))
    have e : γ⁻¹ * a⁻¹ * γ = (γ⁻¹ * a * γ)⁻¹ := by group
    show γ⁻¹ * a⁻¹ * γ ∈ X.NinfU u'
    rw [e]; exact this⟩
end St
section PtInj
end PtInj
section Pin
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def PinHaarEx : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (w : Point D.host.E (D.R.rS + 1)),
    (∃ γ, IsPtRep X u u' w γ) →
    ∃ (μ : Measure X.B.I.Ginf) (c : ℝ≥0∞), IsHaarOnSet X.B.I (StInf X u u' (gamW X u u' w)) μ ∧
      c ≠ 0 ∧ c ≠ ⊤ ∧ μ.map (stCoord X u' w (gamW X u u' w)) = c • muStab X w
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word)
end Pin
section Assembly
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word)
end Assembly
section Places
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
def StV (u u' : D.what₂.Word) (γ : X.B.I.Ginf) (v : InfinitePlace X.B.I.F) : Set (Formalism.REAL.UJ (X.B.I.ε v)) :=
  {y | InN (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u)) (uMat y) ∧
    InN (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u')) (uMat ((γ v)⁻¹ * y * γ v))}
def stCoordV (u' : D.what₂.Word) (w : Point D.host.E (D.R.rS + 1)) (γ : X.B.I.Ginf) (v : InfinitePlace X.B.I.F)
    (y : Formalism.REAL.UJ (X.B.I.ε v)) : FreeE w → ℂ :=
  fun p => ((D.host.rdE : ℂ) ^ (D.R.rS - p.1.1.1)) *
    hJ (X.B.I.ε v) (rv X.B.I v (X.fR ⟨p.1.1.1, by have := p.2.1; omega⟩))
      (uMat ((γ v)⁻¹ * y * γ v) *ᵥ frm X u' D.host.rdE v p.1.2)
def PlaceHaar : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (w : Point D.host.E (D.R.rS + 1))
    (γ : X.B.I.Ginf), IsPtRep X u u' w γ → ∀ v : InfinitePlace X.B.I.F,
    ∃ (μ : Measure (Formalism.REAL.UJ (X.B.I.ε v))) (c : ℝ≥0∞), IsHaarLoc (StV X u u' γ v) μ ∧ c ≠ 0 ∧ c ≠ ⊤ ∧
      μ.map (stCoordV X u' w γ v) = c • Measure.pi (fun _ : FreeE w => (volume : Measure ℂ))
end Places
section Loc
def LocRootHaar : Prop :=
  ∀ (k r : ℕ), 1 ≤ k → ∀ (z z' : Fin (2 * r + k + 1) → ℂ), Formalism.QuantumDeterminants.inWb k r z → 0 < Formalism.QuantumDeterminants.Tz k r z →
    Formalism.QuantumDeterminants.inWb k r z' → 0 < Formalism.QuantumDeterminants.Tz k r z' →
    ∀ (p : Point ℂ (r + 1)) (g₀ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ),
      g₀ ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r) → Formalism.MainNotions.S.ZhatO k r z z' g₀ = ptMat p →
      ∃ (μ₀ : Measure (Formalism.QuantumDeterminants.Mt k r)) (c : ℝ≥0∞), Formalism.MainNotions.S.IsHaarOn (Formalism.MainNotions.S.Rset k r g₀) μ₀ ∧ c ≠ 0 ∧
        c ≠ ⊤ ∧ μ₀.map (Formalism.MainNotions.S.rootCoords k r z' p) = c • volume
end Loc
end Formalism.L2.SG.NGPin


