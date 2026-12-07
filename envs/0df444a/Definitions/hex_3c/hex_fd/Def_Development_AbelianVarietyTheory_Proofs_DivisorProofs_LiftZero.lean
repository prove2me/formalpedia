-- Prove2me | Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:27:00.922+00:00
-- url     : https://prove2.me/theorems/3cfd7300-dea4-55c1-8944-414f52d4a494
-- title:
--   Lift Zero
-- statement:
--   Definitions and structural lemmas for Lift Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftZero.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
import Definitions.hex_b8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbSuccMulVec
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.ThK.FirstCompChain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (σ) in

structure PiLocalization₂ {n n₁ : ℕ} (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁) where

  μ : Measure (unip σ Y H)

  dom : Set (unip σ Y H)

  lev : UA σ Y₁.J →* UA σ Y.J

  tor : UA σ Y.J

  w₁ : ℂ

  w₂ : ℂ
namespace PiLocalization₂
variable {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁}
def op (s : PiLocalization₂ σ Y Y₁ H) (G : UA σ Y.J → ℂ) : UA σ Y₁.J → ℂ :=
  fun h => s.w₁ * GlobalTheory.CtTyp.ctf H s.μ s.dom G (s.lev h * s.tor) + s.w₂ * GlobalTheory.CtTyp.ctf H s.μ s.dom G (s.lev h)
structure Good (s : PiLocalization₂ σ Y Y₁ H) (χa χb : Chr F E) (za zb : ℝ) : Prop where
  frame : ∃ (π : Matrix (Fin n₁) (Fin n) E) (h : GlobalTheory.ThK.FlagSemi.IsFrame σ Y.J Y₁.J H π), s.lev = h.1.levi
  haar : s.μ.IsHaarMeasure
  fund : IsFundamentalDomain ((ratU σ Y.J).subgroupOf (unip σ Y H)) s.dom s.μ
  one : s.μ s.dom = 1
  sep : ∃ t : (AE F E)ˣ, IsLevi (W₁ := Y₁) H t 1 s.tor ∧
    ((GlobalTheory.CtTyp.twAbs χa za t : ℂˣ) : ℂ) ≠ ((GlobalTheory.CtTyp.twAbs χb zb t : ℂˣ) : ℂ) ∧
    s.w₁ = (((GlobalTheory.CtTyp.twAbs χa za t : ℂˣ) : ℂ) - ((GlobalTheory.CtTyp.twAbs χb zb t : ℂˣ) : ℂ))⁻¹ ∧
    s.w₂ = -((GlobalTheory.CtTyp.twAbs χb zb t : ℂˣ) : ℂ) *
      (((GlobalTheory.CtTyp.twAbs χa za t : ℂˣ) : ℂ) - ((GlobalTheory.CtTyp.twAbs χb zb t : ℂˣ) : ℂ))⁻¹
end PiLocalization₂
def Reg {n : ℕ} {Y : Spc F E n} (f : UA σ Y.J → ℂ) : Prop :=
  Continuous f ∧ ∀ γ ∈ ratU σ Y.J, ∀ x, f (γ * x) = f x
variable (σ) in

structure Chain {d d₁ : ℕ} (W : Spc F E d) (H' : Plane E d d₁) (sp : ∀ j : ℕ, Spc F E (d₁ - 2 * j))
    (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))) where

  s0 : PiLocalization₂ σ W (sp 0) H'

  s : ∀ j, PiLocalization₂ σ (sp j) (sp (j + 1)) (pl j)
namespace Chain
variable {d d₁ : ℕ} {W : Spc F E d} {H' : Plane E d d₁} {sp : ∀ j : ℕ, Spc F E (d₁ - 2 * j)}
  {pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))}
def op (C : Chain σ W H' sp pl) (i : ℕ) : (UA σ W.J → ℂ) → (UA σ (sp i).J → ℂ) :=
  Nat.rec (motive := fun i => (UA σ W.J → ℂ) → (UA σ (sp i).J → ℂ)) C.s0.op (fun j T G => (C.s j).op (T G)) i
def lift (C : Chain σ W H' sp pl) (i : ℕ) : UA σ (sp i).J →* UA σ W.J :=
  Nat.rec (motive := fun i => UA σ (sp i).J →* UA σ W.J) C.s0.lev (fun j L => L.comp (C.s j).lev) i
structure Good (C : Chain σ W H' sp pl) (X : Chars F E) (a a' p : ℕ) : Prop where
  s0 : C.s0.Good X.α X.β ((a' : ℝ) / 2) ((a : ℝ) / 2)
  s : ∀ j < p, (C.s j).Good X.α X.β ((a' : ℝ) / 2) (zb a j)
def admitted (C : Chain σ W H' sp pl) (X : Chars F E) (a a' i : ℕ) (G : UA σ W.J → ℂ) : Prop :=
  Reg G ∧ (∃ fa fb, SplitZ (sp 0) H' X.α X.β ((a' : ℝ) / 2) ((a : ℝ) / 2) G fa fb) ∧
    (∀ k < i, Reg (C.op k G) ∧
      ∃ fa fb, SplitZ (sp (k + 1)) (pl k) X.α X.β ((a' : ℝ) / 2) (zb a k) (C.op k G) fa fb) ∧
    Reg (C.op i G)
end Chain
end GlobalTheory.ThK.FirstCompChain
end


