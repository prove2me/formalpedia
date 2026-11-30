-- Prove2me | Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
-- name    : ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:47:07.42668+00:00
-- url     : https://prove2.me/theorems/dc0e48b8-97f6-5b02-95f5-5da6955529df
-- title:
--   Rec Pair Defs
-- statement:
--   Definitions and structural lemmas for Rec Pair Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPairDefs.lean

import Mathlib
import Definitions.hex_f8.hex_1b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecDefs
import Definitions.hex_5f.hex_8a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_QZDefs
import Definitions.hex_ac.hex_53.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Brauer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
def IsPairClass (a : (kbarT p K).V) (χ : charGrp (GK p K)) (c : Br p K) : Prop :=
  ∃ (t : GK p K → ℚ) (m : (Fin 2 → GK p K) → ℤ) (z : (kbarT p K).coch.X 2) (hz : (kbarT p K).coch.d 2 z = 0),
    IsLocallyConstant t ∧ (∀ g, (QuotientAddGroup.mk (t g) : QZ) = χ.1 (Additive.ofMul g)) ∧
    (∀ g, (m g : ℚ) = t (g 0) + t (g 1) - t (g 0 * g 1)) ∧ (∀ g, z.1 g = m g • a) ∧
    c = (kbarT p K).coch.cls 2 z hz
open Classical in

def pairBr (a : Kˣ) (χ : charGrp (GK p K)) : Br p K :=
  if h : ∃ c, IsPairClass p K (ofK p K (Additive.ofMul a)) χ c then h.choose else 0
def pairK (a : Kˣ) (χ : charGrp (GK p K)) : QZ := invBr p K (pairBr p K a χ)
variable {p K L} in

def resChar (h : K ≤ L) : charGrp (GK p K) →+ charGrp (GK p L) where
  toFun χ := ⟨χ.1.comp (MonoidHom.toAdditive (resGK h)),
    (show IsLocallyConstant fun g : GK p K => χ.1 (Additive.ofMul g) from χ.2).comp_continuous
      (resGK_continuous h)⟩
  map_zero' := rfl
  map_add' _ _ := rfl
def TrivOn (χ : charGrp (GK p K)) : Prop := ∀ g ∈ subG p K L, χ.1 (Additive.ofMul g) = 0
def IsRecip (a : Kˣ) (g : GK p K) : Prop :=
  ∀ χ : charGrp (GK p K), TrivOn p K L χ → χ.1 (Additive.ofMul g) = pairK p K a χ
end
end ReciprocityTheory.DiscreteGroups.LocalClassField


