-- Prove2me | Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T17:06:09.189872+00:00
-- url     : https://prove2.me/theorems/dae72a1a-1e13-531d-b1cc-6217b9df4a38
-- title:
--   LUn H
-- statement:
--   Definitions and structural lemmas for LUn H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/LUnH.lean

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_InvMod
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4
namespace UpperTheory.Kd.K4
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
def LUnH (X : Tower Ω ε) (H : Subgroup SL(2, ℤ)) (m : ℕ) (f : X.K) : Prop :=
  f ≠ 0 ∧ f ∈ lev X H ∧ ∀ W : ValuationSubring X.K, X.OverY W → ∃ c ∈ lev X H, c ≠ 0 ∧ W.valuation (f / c ^ m) = 1
def InvH (X : Tower Ω ε) (H : Subgroup SL(2, ℤ)) (m : ℕ) (a : X.Kˣ) : Prop :=
  ∀ γ ∈ H, ∃ h : X.Kˣ, X.sl (ofSL γ) (a : X.K) = a * (h : X.K) ^ m
def IsTr (H Γ : Subgroup SL(2, ℤ)) {ι : Type} (γ : ι → SL(2, ℤ)) : Prop :=
  (∀ i, γ i ∈ Γ) ∧ ∀ δ ∈ Γ, ∃! i, δ * (γ i)⁻¹ ∈ H
def sec (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (w : ℕ) (lam : Fin 2 → ℤ) (a : X.Khat l) : X.Fn l :=
  fun u => ((lam 0 : ℤ_[l]) * u 0 + (lam 1 : ℤ_[l]) * u 1) ^ w • a
def trH (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (w : ℕ) {ι : Type} [Fintype ι] (γ : ι → SL(2, ℤ)) (lam : Fin 2 → ℤ)
    (a : X.Khat l) : X.Fn l :=
  ∑ i, X.act l (γ i : Matrix (Fin 2) (Fin 2) ℤ) (sec X l w lam a)
end UpperTheory.Kd.K4
end


