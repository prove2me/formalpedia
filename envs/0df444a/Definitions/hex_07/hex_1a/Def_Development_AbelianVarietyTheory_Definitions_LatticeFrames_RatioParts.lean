-- Prove2me | Definitions.hex_07.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioParts
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioParts
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T01:49:25.983878+00:00
-- url     : https://prove2.me/theorems/071a9ab5-edda-5961-9b3e-c0e25fb62f49
-- title:
--   Ratio Parts
-- statement:
--   Definitions and structural lemmas for Ratio Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RatioParts.lean

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_72.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnitRatio
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SeeSaw
open GlobalTheory.Fam (UnitRatio)
variable {D : D7} {c : Comm D} (v : VCom c) {𝒯 : Type} (t : 𝒯 → Tup c) (w : ∀ s, VTup (t s)) (F : ∀ s, GlobalTheory.QPl.QFam v (t s))
structure RatioParts (S : 𝒯 → ℕ → Prop) (s₀ : 𝒯) : Prop where
  base : (F s₀).r = 0
  sc : ∀ s j, j < D.R.m → UnitRatio (S s) ((w s).sc j) ((w s₀).sc j)
  cT : ∀ s j ρ, j + 2 * ρ + 2 = D.R.m → UnitRatio (S s) ((w s).cT j) ((w s₀).cT j)
  cI : ∀ s j, j < D.R.m → (t s).cI j * ∏ i, (((F s).Q i).idx (j + 1) : ℂ) = (t s₀).cI j
  cK : ∀ s j, j < D.R.m → UnitRatio (S s) ((t s).cK j) ((t s₀).cK j)
  cP : ∀ s, UnitRatio (S s) (t s).cP (t s₀).cP
end GlobalTheory.SeeSaw
end


