-- Prove2me | Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T01:45:11.14337+00:00
-- url     : https://prove2.me/theorems/ad57ced6-06e4-5c14-8189-72b712c1b05c
-- title:
--   Tail Rd
-- statement:
--   Definitions and structural lemmas for Tail Rd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TailRd.lean

import Mathlib
import Definitions.hex_08.hex_48.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VacOfShape
import Theorems.hex_d8.hex_63.Thm_CCRuleCW_LieW_tail
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2c.hex_4f.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_up
import Theorems.hex_c3.hex_73.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_up
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl
namespace GlobalTheory.SeeSaw
variable {D : D7} {c : Comm D}
def Tup.col (t : Tup c) (i : ℕ) (ψ : t.Col 0) : t.Col i := Nat.rec (motive := fun i => t.Col i) ψ (fun i φ => t.K i φ) i
def iterS {α β : Type} (S : β → α → α) (ε : ℕ → β) (n : ℕ) (x : α) : α :=
  Nat.rec (motive := fun _ => α) x (fun i y => S (ε (2 * i)) y) n
def Tup.KBack (t : Tup c) : Prop :=
  ∀ j, j < D.R.m → t.cK j ≠ 0 ∧ ∀ y', ∃ (n : ℕ) (y : Fin n → c.Fr j) (P : Fin n → PolF D (c.X (j + 1)).rank (c.X j).rank),
    ∀ ψ ∈ t.Ram j, ∀ γ, t.cK j • t.rd (j + 1) γ (t.K j ψ) y' =
      ∑ a, ∑ α, (t.ker j α γ).lift c.ψ c.θ (c.x j) (c.x (j + 1)) (P a) (t.rd j α ψ (y a))
def Tup.TailRd (t : Tup c) : Prop :=
  ∀ n (h : n = D.R.m), ∀ ψ ∈ t.Ram n, ∀ ψ' ∈ t.Ram n, ∀ a : ℂ, (∀ β y, t.rd n β ψ y = a • t.rd n β ψ' y) →
    ∀ F, t.tail n h ψ F = a * t.tail n h ψ' F
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {ι : Type} (o : TDat c k ι)
def TDat.cL (o : TDat c k ι) (j : ℕ) : ℂ :=
  ((((resCard k : ℝ) ^ ((((c.X (j + 1)).rank : ℝ) - (c.X j).rank) / 2) : ℝ) : ℂ)) ^ o.I.length
def LiftS (t : Tup c) : Prop :=
  ∀ j, j < D.R.m → ∀ α γ P, ∀ φ ∈ o.Ram j, (t.ker j α γ).lift c.ψ c.θ (c.x j) (c.x (j + 1)) P φ ∈ o.Ram (j + 1) ∧
    ∀ η : ι → 𝓀[k]ˣ, o.S (fun _ => η) (j + 1) ((t.ker j α γ).lift c.ψ c.θ (c.x j) (c.x (j + 1)) P φ) =
      o.cL j • (t.ker j α γ).lift c.ψ c.θ (c.x j) (c.x (j + 1)) P (o.S (fun _ => η) j φ)
structure ReadS (t : Tup c) (ε : ℕ → ι → 𝓀[k]ˣ) (S₀ : (ι → 𝓀[k]ˣ) → t.Col 0 → t.Col 0) : Prop where
  ram : ∀ j, j ≤ D.R.m → ∀ ψ ∈ t.Ram j, ∀ α y, t.rd j α ψ y ∈ o.Ram j
  S : ∀ j, j + 2 ≤ D.R.m → ∀ ψ ∈ t.Ram j, ∀ α y, t.rd j α (t.S j ψ) y = o.S ε j (t.rd j α ψ y)
  S₀ : ∀ η, ∀ ψ ∈ t.Ram 0, S₀ η ψ ∈ t.Ram 0 ∧ ∀ α y, t.rd 0 α (S₀ η ψ) y = o.S (fun _ => η) 0 (t.rd 0 α ψ y)
def TDat.cS (o : TDat c k ι) (n : ℕ) : ℂ := ∏ i ∈ Finset.range n, ∏ j ∈ Finset.range (2 * i), o.cL j
def CommX (t : Tup c) (ε : ℕ → ι → 𝓀[k]ˣ) (S₀ : (ι → 𝓀[k]ˣ) → t.Col 0 → t.Col 0) : Prop :=
  ∀ n (h : 2 * n = D.R.m), ∀ ψ ∈ t.Ram 0, ∀ F,
    t.tail (2 * n) h (t.up n ψ) F = o.cS n * t.tail (2 * n) h (t.col (2 * n) (iterS S₀ ε n ψ)) F
end GlobalTheory.SeeSaw
end


