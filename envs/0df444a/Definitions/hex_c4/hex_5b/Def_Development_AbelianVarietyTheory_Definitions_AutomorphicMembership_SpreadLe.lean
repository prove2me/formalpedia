-- Prove2me | Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T18:02:49.694486+00:00
-- url     : https://prove2.me/theorems/c45bbd63-99a5-5604-abb5-7d18ba5af640
-- title:
--   Spread Le
-- statement:
--   Definitions and structural lemmas for Spread Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SpreadLe.lean

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
structure PreX (B : Pre) where
  piG : Fin 2 → 𝓞 B.host.E
  piG_K : ∀ i, (piG i : B.host.E) ∈ B.host.K
  piG_norm : ∀ i, (piG i : B.host.E) * B.host.conj (piG i : B.host.E) = (B.host.g i : B.host.E)
  piG_cong : ∀ i, ((B.host.QS * B.host.q * B.host.d : ℕ) : 𝓞 B.host.E) ∣ piG i - 1
  piT : B.Word → 𝓞 B.host.E
  piT_K : ∀ u, (piT u : B.host.E) ∈ B.host.K
  piT_norm : ∀ u, (piT u : B.host.E) * B.host.conj (piT u : B.host.E) = (B.T u : B.host.E)
  piT_cong : ∀ u, ((B.host.QS * B.host.q * B.host.d * (B.host.g 0 * B.host.g 1) ^ 2 : ℕ) : 𝓞 B.host.E) ∣ piT u - 1
  pde_split : (Ideal.primesOver (Ideal.span {(B.host.pde : ℤ)}) (𝓞 B.host.E)).ncard = Module.finrank ℚ B.host.E ∧
    (Ideal.primesOver (Ideal.span {(B.host.pde' : ℤ)}) (𝓞 B.host.E)).ncard = Module.finrank ℚ B.host.E
  ccK_top : B.host.ccK = ⊤
  e_even : ∀ j : Fin B.R.m, UpperTheory.MUQ (fun τ : Tau B.R => B.host.emb (τ : B.R.GG)) (fun τ => (B.hc τ).e j)

  hcW_inj : Function.Injective B.hcW

  a : ℝ
  g_big : ∀ i, 2 * B.R.f * B.R.k < B.host.g i - 1
  T_gt : ∀ u, 4 * a < (B.T u : ℝ)
  a_gt : ((2 * B.R.f * B.R.N B.R.m + 1 : ℕ) : ℝ) < 4 * a
  spread_le : ∀ u j, j ≤ B.R.m → ∀ τ, ((Formalism.BasicNotions.Examples₂.lamOf (B.hcW u τ) j).spread : ℝ) ≤ 2 * a
def Base.tauLL (B : Base) (τ : Tau B.R) : B.host.E →+* B.LL :=
  B.embE.comp (B.host.sigmaOf (τ : B.R.GG) : B.host.E →+* B.host.E)
end GlobalTheory.Mem
end


