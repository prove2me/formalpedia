-- Prove2me | Definitions.hex_1f.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_KerJoinS
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_KerJoinS
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:21:46.167867+00:00
-- url     : https://prove2.me/theorems/1fefd741-32f4-5888-9188-28f49ecf59ef
-- title:
--   Ker Join S
-- statement:
--   Definitions and structural lemmas for Ker Join S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/KerJoinS.lean

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_f6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.RowDict Formalism.L2.SG.ColDict Formalism.L2.SG.ProjRows
set_option linter.dupNamespace false
namespace Formalism.L2.SG.KerJoinS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section SSide
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X} (hF : FinX Y) (I : SIso D.s (sOf hF))
def colS (u : D.what₂.Word) (φ : D.what₂.Mu u) : ColT (hF.shInj u) :=
  I.eCu u ((D.s_Cu u).symm ⟨(D.eMu u φ).1, (D.eMu u φ).2.1⟩)
end SSide
section Unfold
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter)
def perU (Fs : Set X.B.I.GA) (f : X.B.I.L2 X.B.μf X.B.fund) (T : Cu X u hK) : ℂ :=
  ∫ g in Fs, X.B.I.ext f g * Ph X u hK T g ∂(X.B.I.muA X.B.μf)
def BesselUnfold (Dt Fs : Set X.B.I.GA) : Prop :=
  IsReps X u Dt → InHH X u hK → IFinite X u hK → PhWellDef X u hK → PhProps X u hK →
    Formalism.L2.SG.WuDecay.FoldOK X u hK →
    IsFundamentalDomain (Srat X u) Fs (X.B.I.muA X.B.μf) →
    ∀ (f : X.B.I.L2 X.B.μf X.B.fund) (T : Cu X u hK),
      IntegrableOn (fun g => X.B.I.ext f g * Ph X u hK T g) Fs (X.B.I.muA X.B.μf) ∧
      ⟪star f, PuFun X u hK Dt T⟫_ℂ = perU X u hK Fs f T
def PoincareSeriesHypotheses (Dt Fs : Set X.B.I.GA) : Prop :=
  IsReps X u Dt ∧ InHH X u hK ∧ IFinite X u hK ∧ PhWellDef X u hK ∧ PhProps X u hK ∧
    Formalism.L2.SG.WuDecay.FoldOK X u hK ∧ IsFundamentalDomain (Srat X u) Fs (X.B.I.muA X.B.μf)
end Unfold
section Ker
variable {D : D7} (X : HidaSetting D) (G : GoodOp X) (j : D.what₂.EE ≃ₗᵢ[ℂ] EEC X G)
  {Fm : ∀ u, Formalism.L2.Forms.Forms0 D u} (Tr : ∀ u, Transport X u (Fm u)) (hK : X.LevelSubgroupCharacter)
def rowL (F : D.what₂.EE) : X.B.I.L2 X.B.μf X.B.fund := ((j F : EEC X G) : L2X X)
def KerSide (Fs : D.what₂.Word → Set X.B.I.GA) : Prop :=
  ∃ V : D.what₂.EE ≃ₗᵢ[ℂ] D.what₂.EE, ∀ u, ∃ a : ℂ, a ≠ 0 ∧ ∃ U : D.what₂.Mu u ≃ₗᵢ[ℂ] D.what₂.Mu u,
    ∀ (φ : D.what₂.Mu u) (F : D.what₂.Amb D.what₂.mu0), F ∈ D.what₂.V0 D.what₂.mu0 →
    ∀ T : Cu X u hK, colDictL X (Tr u) hK T =
        ((D.eMu u (U φ) : (D.mem u).A.Mram) : (D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) →
      D.what₂.perCol u D.what₂.mu0 φ F = a * perU X u hK (Fs u) (rowL X G j (V (D.what₂.iota D.what₂.mu0 F))) T
def KerJoinS (Dt : D.what₂.Word → Set X.B.I.GA) : Prop :=
  ∃ V : D.what₂.EE ≃ₗᵢ[ℂ] D.what₂.EE, ∀ u, ∃ a : ℂ, a ≠ 0 ∧ ∃ U : D.what₂.Mu u ≃ₗᵢ[ℂ] D.what₂.Mu u,
    ∀ (φ : D.what₂.Mu u) (F : D.what₂.Amb D.what₂.mu0), F ∈ D.what₂.V0 D.what₂.mu0 →
    ∀ T : Cu X u hK, colDictL X (Tr u) hK T =
        ((D.eMu u (U φ) : (D.mem u).A.Mram) : (D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) →
      D.what₂.perCol u D.what₂.mu0 φ F =
        a * ⟪((conjHH X G (j (V (D.what₂.iota D.what₂.mu0 F))) : HHX X) : L2X X), PuFun X u hK (Dt u) T⟫_ℂ
end Ker
section Bessel
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X} (hF : FinX Y) (I : SIso D.s (sOf hF))
  {Fm : ∀ u, Formalism.L2.Forms.Forms0 D u} (Tr : ∀ u, Transport X u (Fm u))
def ColJoinS : Prop :=
  ∀ u, ∃ W : D.what₂.Mu u ≃ₗᵢ[ℂ] D.what₂.Mu u, ∀ ψ : D.what₂.Mu u,
    colDictL X (Tr u) Y.hK (colS hF I u (W ψ) : Cu X u Y.hK) =
      ((D.eMu u ψ : (D.mem u).A.Mram) : (D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ)
end Bessel
end Formalism.L2.SG.KerJoinS


