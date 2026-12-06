-- Prove2me | Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:58:37.560134+00:00
-- url     : https://prove2.me/theorems/214b1edf-f0e0-5115-bb5c-36a160862965
-- title:
--   Is Max Th One
-- statement:
--   Definitions and structural lemmas for Is Max Th One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMaxThOne.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaFac
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
structure WStable (B : Base F E) (om : Rep σ Y W) (D N : Submodule ℂ (Fn F n d)) : Prop where
  fin : ∀ v : Pl F, ∀ h ∈ UAt σ W (evFin F v), ∀ Φ ∈ N, om (1, h) Φ ∈ N
  lie : ∀ γ ∈ Lines σ W, ∀ Φ ∈ N, ∀ Φ₁ ∈ D,
    (∀ x, HasDerivAt (fun t : ℝ => om (1, γ (Multiplicative.ofAdd t)) Φ x) (Φ₁ x) 0) → Φ₁ ∈ N
  cpt : ∀ k ∈ KInf σ W B.emb, ∀ Φ ∈ N, om (1, k) Φ ∈ N
structure CoinvLe (B : Base F E) (om : Rep σ Y W) (D N : Submodule ℂ (Fn F n d)) : Prop where
  fin : ∀ v : Pl F, ∀ g ∈ UAt σ Y (evFin F v), ∀ Φ ∈ D, om (g, 1) Φ - Φ ∈ N
  lie : ∀ γ ∈ Lines σ Y, ∀ Φ ∈ D, ∀ Φ₁ ∈ D,
    (∀ x, HasDerivAt (fun t : ℝ => om (γ (Multiplicative.ofAdd t), 1) Φ x) (Φ₁ x) 0) → Φ₁ ∈ N
  cpt : ∀ k ∈ KInf σ Y B.emb, ∀ Φ ∈ D, om (k, 1) Φ - Φ ∈ N
structure IsMaxTh (B : Base F E) (om : Rep σ Y W) (D N : Submodule ℂ (Fn F n d)) : Prop where
  le : N ≤ D
  ne : N ≠ D
  coinv : CoinvLe B om D N
  stab : WStable B om D N
  max : ∀ N' : Submodule ℂ (Fn F n d), N ≤ N' → N' ≤ D → WStable B om D N' → N' = N ∨ N' = D
end GlobalTheory.ThetaFac
end
namespace GlobalTheory.ThetaFac
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
end GlobalTheory.ThetaFac


