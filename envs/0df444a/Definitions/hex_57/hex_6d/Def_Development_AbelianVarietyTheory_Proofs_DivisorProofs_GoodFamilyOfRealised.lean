-- Prove2me | Definitions.hex_57.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFamilyOfRealised
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFamilyOfRealised
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:09:34.919517+00:00
-- url     : https://prove2.me/theorems/576de060-03cd-5ab6-bf3f-7167f42966b1
-- title:
--   Good Family Of Realised
-- statement:
--   Definitions and structural lemmas for Good Family Of Realised, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFamilyOfRealised.lean

import Mathlib
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GoodCharsCompare
open Polynomial NumberField Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues Formalism.MainNotions.PrimeDegreeVariant
section Conclusion
variable {K G : Type} [Field K] [Group G]
def ConclFinset (emb : K →+* ℂ) (Y : Set (G → ℂ)) : Prop :=
  ∃ Xg : Finset (G → K), (∀ ch, ch ∈ Y ↔ ∃ c ∈ Xg, ∀ t, ch t = emb (c t)) ∧ (∀ c ∈ Xg, IsAbsIrrChar c) ∧
    ∃ T : GoodSet K G, ∀ c, c ∈ Xg ↔ ∃ s : T.S, ∀ t, c t = LinearMap.trace K (T.W s) (T.tau s t)
def ConclRange (σ : K →+* ℂ) (Y : Set (G → ℂ)) : Prop :=
  (∀ Θ ∈ Y, ∃ ΘK : G → K, (∀ t, σ (ΘK t) = Θ t) ∧ IsAbsIrrChar ΘK) ∧
    ∃ T : GoodSet K G, (Set.range fun (s : T.S) (t : G) => σ (LinearMap.trace K (T.W s) (T.tau s t))) = Y
end Conclusion
section OnePrime
variable {g : ℕ} [Fact g.Prime] {P : Type} {r m : ℕ}
def FullGood (ω : P → Fbar g →*₀ ℂ) (η : P → Fin m → (ZMod g)ˣ → ℂ) (τ : P → GL (Fin r) (ZMod g) → ℂ) : Prop :=
  ∃ (f : P → (ZMod g)[X]) (c : P → Fin m → (ZMod g)ˣ), (∀ v j, IsTameLabel (ω v) (η v j) (c v j)) ∧
    IsGood r g f (fun v (js : Fin m × Bool) => if js.2 then c v js.1 else (c v js.1)⁻¹) ∧
    ∀ v, IndefiniteRowSideFullHecke.CuspValueComparison.IsTypeChar (ω v) (f v) (τ v)
def TorusGood (ι : P → (Fbar g)ˣ →* ℂˣ) (η : P → Fin m × Bool → (ZMod g)ˣ → ℂ)
    (τ : P → GL (Fin r) (ZMod g) → ℂ) : Prop :=
  ∃ (f : P → (ZMod g)[X]) (c : P → Fin m × Bool → (ZMod g)ˣ), (∀ v j, IsCharLabel (ι v) (η v j) (c v j)) ∧
    IsGood r g f c ∧ ∀ v, IndefiniteRowSideFullHecke.TameCharacterTorusValues.IsTypeChar (ι v) (f v) (τ v)
end OnePrime
section Global
variable {E : Type} [Field E] [NumberField E] [StarRing E] {gp : Fin 2 → ℕ} [∀ i, Fact (gp i).Prime]
  {pb : Fin 2 → 𝓞 E} {K : Type} [Field K]
def placeEquiv (hT : IsTypeDatum gp pb) (i : Fin 2) : PlacesOver pb i ≃ ↥(primesOf (pb i)) where
  toFun v := ⟨v.1.1, mem_primesOf.2 ⟨pb_ne_zero hT i, v.2⟩⟩
  invFun v := ⟨toBoth hT i v, (mem_primesOf.1 v.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def eta (hT : IsTypeDatum gp pb) (m : ℕ) (σ : K →+* ℂ) (χ : ℕ → ∀ PP : Pl E, (kP PP)ˣ →* Kˣ) (i : Fin 2)
    (v : ↥(primesOf (pb i))) (j : Fin m) (z : (ZMod (gp i))ˣ) : ℂ :=
  σ (χ (j.val + 1) v.1 (Units.map ((resIso hT i v : ZMod (gp i) →+* kP v.1) : ZMod (gp i) →* kP v.1) z) : Kˣ)
end Global
end GlobalTheory.GoodCharsCompare


