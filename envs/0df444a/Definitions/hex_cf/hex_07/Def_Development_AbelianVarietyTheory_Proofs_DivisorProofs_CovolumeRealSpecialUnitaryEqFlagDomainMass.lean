-- Prove2me | Definitions.hex_cf.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeRealSpecialUnitaryEqFlagDomainMass
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeRealSpecialUnitaryEqFlagDomainMass
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T13:30:15.425158+00:00
-- url     : https://prove2.me/theorems/cf07df11-1999-59de-ada3-dfcc9e42b53e
-- title:
--   Covolume Real Special Unitary Eq Flag Domain Mass
-- statement:
--   Definitions and structural lemmas for Covolume Real Special Unitary Eq Flag Domain Mass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeRealSpecialUnitaryEqFlagDomainMass.lean

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_ae.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfB
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnRmul
import Definitions.hex_b1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarSpecialUnitaryLyingOverFlagDomainStatement
import Definitions.hex_ff.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarSpecialUnitaryEqSmulHaarStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SUCovol
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
def idF (Ψ : Finset (E →+* ℂ)) (r : ℕ) : Frame Ψ r := fun _ => (1 : Matrix (Fin r) (Fin r) ℂ)
def invB {Ψ : Finset (E →+* ℂ)} (b : Frame Ψ r) : Frame Ψ r :=
  fun τ => ((mat b τ)⁻¹ : Matrix (Fin r) (Fin r) ℂ)
def frOf (X : Data E r) (x : Frame X.Ψ r) (g : realSU X.Ψ X.Gm) : Frame X.Ψ r :=
  X.lmulC (fun τ => (((g : realSU X.Ψ X.Gm) : X.Ψ → GL (Fin r) ℂ) τ : Matrix (Fin r) (Fin r) ℂ)) x
end GlobalTheory.SUCovol
namespace GlobalTheory.SUCovol
end GlobalTheory.SUCovol


