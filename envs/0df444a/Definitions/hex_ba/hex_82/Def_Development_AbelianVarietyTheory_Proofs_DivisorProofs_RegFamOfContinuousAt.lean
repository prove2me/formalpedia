-- Prove2me | Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:58:50.096153+00:00
-- url     : https://prove2.me/theorems/ba824984-9fd0-52af-84b4-42cef42688cc
-- title:
--   Reg Fam Of Continuous At
-- statement:
--   Definitions and structural lemmas for Reg Fam Of Continuous At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegFamOfContinuousAt.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.ThK.DblKer
open Classical in

def regFam {Y : Type} (Ei : ℂ → Y → ℂ) (s : ℂ) (y : Y) : ℂ :=
  if h : ∀ y, ∃ c, Tendsto (fun t => Ei t y) (𝓝[≠] s) (𝓝 c) then (h y).choose else 0
theorem regFam_eq_of_tendsto {Y : Type} {Ei : ℂ → Y → ℂ} {s : ℂ} {v : Y → ℂ}
    (h : ∀ y, Tendsto (fun t => Ei t y) (𝓝[≠] s) (𝓝 (v y))) (y : Y) : regFam Ei s y = v y := by
  have h' : ∀ y, ∃ c, Tendsto (fun t => Ei t y) (𝓝[≠] s) (𝓝 c) := fun y => ⟨v y, h y⟩
  rw [regFam, dif_pos h']
  exact tendsto_nhds_unique (h' y).choose_spec (h y)
theorem regFam_of_continuousAt {Y : Type} {Ei : ℂ → Y → ℂ} {s : ℂ} (h : ∀ y, ContinuousAt (fun t => Ei t y) s)
    (y : Y) : regFam Ei s y = Ei s y :=
  regFam_eq_of_tendsto (fun y => (h y).tendsto.mono_left nhdsWithin_le_nhds) y
example {Y : Type} (f : Y → ℂ) (s : ℂ) (y : Y) : regFam (fun _ => f) s y = f y :=
  regFam_of_continuousAt (Ei := fun _ => f) (s := s) (fun y => continuousAt_const (y := f y)) y
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def chiInv (χ : Chr F E) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (h : UA σ J) : ℂ :=
  (((χ (Matrix.GeneralLinearGroup.det h.1))⁻¹ : Circle) : ℂ)
def dblKer {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E} (κ : ℂ)
    (Ei : ℂ → UA σ J₂ → ℂ) (i : UA σ J × UA σ J →* UA σ J₂) (χ : Chr F E) (s : ℂ) (h h' : UA σ J) : ℂ :=
  κ * (regFam Ei s (i (h, h')) * chiInv χ h')
def dbl {n : ℕ} (W : Spc F E n) : Spc F E (n + n) where
  J := GlobalTheory.Doubling.dblGram finSumFinEquiv W.J
  L := GlobalTheory.Doubling.sumLat finSumFinEquiv W.L W.L
  θ := fun w => GlobalTheory.Doubling.blkMat finSumFinEquiv (W.θ w) (-W.θ w)
  bas := fun _ => 1
end GlobalTheory.ThK.DblKer
end


