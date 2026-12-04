-- Prove2me | Definitions.hex_4f.hex_89.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TowerIsChain
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_TowerIsChain
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:15:49.801024+00:00
-- url     : https://prove2.me/theorems/4f893b99-e8b7-57d0-ba71-6cc414b62319
-- title:
--   Tower Is Chain
-- statement:
--   Definitions and structural lemmas for Tower Is Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TowerIsChain.lean

import Mathlib
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepsOnto
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
namespace GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section OfTower
variable (W : GlobalTheory.Core.Rk.Tower D)
def comOf : Com D := ⟨W.θ, W.ψ, W.toLevCh.mu (), W.eta, W.Pg, W.triv, W.chi⟩
def stageY (j : ℕ) : PiLocalization₂ D :=
  ⟨Yc D j, parB (Ptw D) (min j D.R.m), W.MY j, W.ΛY j, W.βY j, W.datYt () j W.triv, W.νY j, W.fdY j⟩
def stageX : PiLocalization₂ D := ⟨D.sp.X', parB (Ptw D) D.R.m, W.MX, W.ΛX, W.βX, W.datXt (), W.νX, W.fdX⟩
def stepY (k : ℕ) : Step (comOf W) (stageY W k) (stageY W (k + 1)) := ⟨W.ωY k, W.vY k, W.ItY k, W.ioY k⟩
def stepX : Step (comOf W) (stageY W (D.R.m - 1)) (stageX W) := ⟨W.ωX, W.vX, W.ItX, W.ioX⟩
def TowerIsChain : Prop :=
  (comOf W).Is ∧ (∀ j < D.R.m, (stageY W j).Is (comOf W) j) ∧ (stageX W).Is (comOf W) D.R.m ∧
    (∀ k, k + 1 < D.R.m → (stepY W k).Is (k + 1)) ∧ (stepX W).Is D.R.m
end OfTower
def PiLocalization₂.InFlag (s : PiLocalization₂ D) (κ : GA D s.V) : Prop :=
  κ ∈ GfC s.V ∧ Lev.finE s.V κ ∈ Formalism.L2.DIV.parLev D.sp.cm s.V.gram s.β s.L
def PiLocalization₂.ch (s : PiLocalization₂ D) (κ : GA D s.V) : ℂ := Lev.levChi s.V s.β (Lev.flagL s.L) κ
def Moved {c : Com D} {s : PiLocalization₂ D} (κ : GA D s.V) (y y' : s.CC c) : Prop :=
  ∀ w g, PiLocalization₂.val y' w g = (s.ch κ)⁻¹ * PiLocalization₂.val y w (g * κ)
def SameBlock (s s' : PiLocalization₂ D) (κ : GA D s.V) (κ' : GA D s'.V) : Prop :=
  HEq (Formalism.L2.DIV.rTup s.β s.L (Lev.finE s.V κ)) (Formalism.L2.DIV.rTup s'.β s'.L (Lev.finE s'.V κ'))
def PairLaw (D : D7) : Prop := ForStep D fun c _ s s' p => c.P.H = ⊥ → ∀ κ κ', s.InFlag κ → s'.InFlag κ' → SameBlock s s' κ κ' →
  ∀ φ, p.ω (κ, κ') (p.pt φ) = (s.ch κ * (s'.ch κ')⁻¹) • p.pt φ
def StepEqv (D : D7) : Prop := ForStep D fun c _ s s' p => c.P.H = ⊥ → ∀ κ κ', s.InFlag κ → s'.InFlag κ' → SameBlock s s' κ κ' →
  ∀ y y' : s'.CC c, Moved κ' y y' → Moved κ (p.io y) (p.io y')
def ActCC (D : D7) : Prop := ForStage D fun c _ s => c.P.H = ⊥ →
  (∀ κ, s.InFlag κ → ∀ y : s.CC c, ∃ y', Moved κ y y') ∧ Lev.LiftsExist s.V s.β s.L
example (s : PiLocalization₂ D) (κ : GA D s.V) : SameBlock s s κ κ := HEq.rfl
end GlobalTheory.ChainOnto
end


