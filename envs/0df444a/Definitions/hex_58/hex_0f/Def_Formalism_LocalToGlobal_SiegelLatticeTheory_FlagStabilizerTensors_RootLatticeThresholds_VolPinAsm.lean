-- Prove2me | Definitions.hex_58.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolPinAsm
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolPinAsm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:25:53.04958+00:00
-- url     : https://prove2.me/theorems/580fa3e8-9590-57cd-b042-e883b120e394
-- title:
--   Vol Pin Asm
-- statement:
--   Definitions and structural lemmas for Vol Pin Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/VolPinAsm.lean

import Mathlib
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_84.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CovolIdx
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
import Definitions.hex_af.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexFiniteNonzero
import Definitions.hex_fa.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexAStable
import Definitions.hex_ab.hex_4d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPinG
import Definitions.hex_7c.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormTransp
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_78.hex_31.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_stClosed
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
namespace Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def StG (w : Point D.host.E (D.R.rS + 1)) : Subgroup (Formalism.L2.SG.PairVal.GLR D) where
  carrier := Formalism.L2.SG.Pf.StabilizerIndexVolumes.StSet (ptMat w)
  one_mem' := (Formalism.L2.SG.Pf.StabilizerIndexVolumes.stClosed D.host.E _ (ptMat w)).1
  mul_mem' := fun {a b} ha hb => (Formalism.L2.SG.Pf.StabilizerIndexVolumes.stClosed D.host.E _ (ptMat w)).2.1 a ha b hb
  inv_mem' := fun {a} ha => (Formalism.L2.SG.Pf.StabilizerIndexVolumes.stClosed D.host.E _ (ptMat w)).2.2 a ha
def bOf (w : Point D.host.E (D.R.rS + 1)) (β : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D :=
  (ptMat w)⁻¹ * ((β⁻¹ : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) * ptMat w
variable {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
def phiV (X : HidaSetting D) (v : InfinitePlace X.B.I.F) : D.host.E →+* ℂ :=
  (X.B.I.φ v).comp (X.ιE.symm : D.host.E →+* X.B.I.E)
def DictProps (t : TT Y u u') (w : Point D.host.E (D.R.rS + 1))
    (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (L : Formalism.L2.SG.PairVal.MatR D)
    (γw s c : X.B.I.Ginf) (Φ : StG w →* X.B.I.Ginf) : Prop :=
  Function.Injective Φ ∧ (∀ β, c⁻¹ * Φ β * c ∈ Formalism.L2.SG.TermOp.Vanish.Rset t) ∧
  (∀ y, (∃ β : StG w, (β : Formalism.L2.SG.PairVal.GLR D) ∈
      Formalism.L2.SG.PairVal.stabAut D u u' (X.Fu u) (Y.what₂ u) t.toTerm F' L ∧ Φ β = y) ↔
    ∃ r ∈ Formalism.L2.SG.TermOp.ROinf t, y = c * r * c⁻¹) ∧
  ∃ σ : Formalism.L2.SG.RealObj.FreeE w → ℂ, (∀ p, ‖σ p‖ = (D.host.rdE : ℝ) ^ (p.1.2.val - p.1.1.val)) ∧
    ∃ A : InfinitePlace X.B.I.F → (Formalism.L2.SG.RealObj.FreeE w → ℂ) →ₗ[ℂ] (Formalism.L2.SG.RealObj.FreeE w → ℂ),
      (∀ v x x' p, (∀ q : Formalism.L2.SG.RealObj.FreeE w, q.1.2.val - q.1.1.val < p.1.2.val - p.1.1.val → x q = x' q) →
        A v x p - x p = A v x' p - x' p) ∧
      ∀ (β : StG w) v, Formalism.L2.SG.RealObj.stCoord X u' w γw (s⁻¹ * (c⁻¹ * Φ β * c) * s) v =
        A v (fun p => σ p * phiV X v (((ptMat w)⁻¹ * ((β : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) *
          ptMat w) p.1.1 p.1.2))
def DictC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word) (t : TT Y u u'), t.relevant → t.G ≠ 0 →
    ∀ w, t.toTerm.atPt w → ∀ (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (L U : Formalism.L2.SG.PairVal.MatR D),
      Formalism.L2.SG.PairVal.NormRep t.toTerm w F' L U → ∀ (γw s s' : X.B.I.Ginf),
      Formalism.L2.SG.RealObj.IsPtRep X u u' w γw → s ∈ X.SinfU u → s' ∈ X.SinfU u' → t.pt.1 = s * γw * s'⁻¹ →
      ∃ (c : X.B.I.Ginf) (Φ : StG w →* X.B.I.Ginf), DictProps t w F' L γw s c Φ
def CovolOneC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word) (t : TT Y u u'), t.relevant → t.G ≠ 0 →
    ∀ w, t.toTerm.atPt w → ∀ (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (L U : Formalism.L2.SG.PairVal.MatR D),
      Formalism.L2.SG.PairVal.NormRep t.toTerm w F' L U → ∀ (γw s s' : X.B.I.Ginf) (μw : Measure X.B.I.Ginf),
      Formalism.L2.SG.RealObj.IsPtRep X u u' w γw → s ∈ X.SinfU u → s' ∈ X.SinfU u' → t.pt.1 = s * γw * s'⁻¹ →
      IsHaarOnSet X.B.I (Formalism.L2.SG.RealObj.StInf X u u' γw) μw →
      μw.map (Formalism.L2.SG.RealObj.stCoord X u' w γw) = Formalism.L2.SG.RealObj.muStab X w →
      ∀ (c : X.B.I.Ginf) (Φ : StG w →* X.B.I.Ginf), DictProps t w F' L γw s c Φ →
      ∃ KA : Set X.B.I.Ginf, MeasurableSet KA ∧
        (∀ y, c⁻¹ * y * c ∈ Formalism.L2.SG.TermOp.Vanish.Rset t → ∃! x, x ∈
          ((Formalism.L2.SG.PairVal.stabInt D u u' Y.δ Y.M w).subgroupOf (StG w)).map Φ ∧ x * y ∈ KA) ∧
        ((μw.map (fun y => s * y * s⁻¹)).map (fun y => c * y * c⁻¹)) KA = 1
def CovolOne3C : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), (∀ i, 3 ≤ D.host.g i) → PrimeHyp D u (Tu D u') →
    ∀ (t : TT Y u u'), t.relevant → t.G ≠ 0 →
    ∀ w, t.toTerm.atPt w → ∀ (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (L U : Formalism.L2.SG.PairVal.MatR D),
      Formalism.L2.SG.PairVal.NormRep t.toTerm w F' L U → ∀ (γw s s' : X.B.I.Ginf) (μw : Measure X.B.I.Ginf),
      Formalism.L2.SG.RealObj.IsPtRep X u u' w γw → s ∈ X.SinfU u → s' ∈ X.SinfU u' → t.pt.1 = s * γw * s'⁻¹ →
      IsHaarOnSet X.B.I (Formalism.L2.SG.RealObj.StInf X u u' γw) μw →
      μw.map (Formalism.L2.SG.RealObj.stCoord X u' w γw) = Formalism.L2.SG.RealObj.muStab X w →
      ∀ (c : X.B.I.Ginf) (Φ : StG w →* X.B.I.Ginf), DictProps t w F' L γw s c Φ →
      ∃ KA : Set X.B.I.Ginf, MeasurableSet KA ∧
        (∀ y, c⁻¹ * y * c ∈ Formalism.L2.SG.TermOp.Vanish.Rset t → ∃! x, x ∈
          ((Formalism.L2.SG.PairVal.stabInt D u u' Y.δ Y.M w).subgroupOf (StG w)).map Φ ∧ x * y ∈ KA) ∧
        ((μw.map (fun y => s * y * s⁻¹)).map (fun y => c * y * c⁻¹)) KA = 1
section Assembly
instance countable_hostE (D : D7) : Countable D.host.E := by
  let b := Module.finBasis ℚ D.host.E
  exact Function.Injective.countable b.equivFun.injective
instance countable_GLR (D : D7) : Countable (Formalism.L2.SG.PairVal.GLR D) :=
  Function.Injective.countable
    (f := fun g : Formalism.L2.SG.PairVal.GLR D => fun i j => (g : Formalism.L2.SG.PairVal.MatR D) i j)
    (fun a b h => Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))
end Assembly
end Formalism.L2.SG.Pf.VolPinAsm


