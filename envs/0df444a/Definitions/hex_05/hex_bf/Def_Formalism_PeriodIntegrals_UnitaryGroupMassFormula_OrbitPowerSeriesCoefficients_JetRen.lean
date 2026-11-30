-- Prove2me | Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:11:54.196919+00:00
-- url     : https://prove2.me/theorems/05bf4b21-4463-430d-b320-8f8356bb143f
-- title:
--   Jet Ren
-- statement:
--   Definitions and structural lemmas for Jet Ren, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean

import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace PI.OrbJet.OJ
section Rename₂
variable {Lt Lt' : Type} {N0 N1 : ℕ}
def pEmb (φ : Lt ↪ Lt') (γ : Type) : Lt × γ ↪ Lt' × γ := φ.prodMap (Function.Embedding.refl γ)
def xzMap (φ : Lt ↪ Lt') : XZ Lt N0 N1 → XZ Lt' N0 N1 :=
  Sum.map (pEmb φ (ℕ × Fin N0)) (pEmb φ (Fin N0 × Fin N1))
def xzEmb (φ : Lt ↪ Lt') : XZ Lt N0 N1 ↪ XZ Lt' N0 N1 :=
  ⟨xzMap φ, Function.Injective.sumMap (pEmb φ _).injective (pEmb φ _).injective⟩
variable [Fintype Lt] [DecidableEq Lt] [Fintype Lt'] [DecidableEq Lt'] (l : ℕ) [Fact l.Prime]
end Rename₂
end PI.OrbJet.OJ
end


