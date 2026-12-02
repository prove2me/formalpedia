-- Prove2me | solution 1 for PI.OmLocU.UnitaryOrbitCounting.orbAll_of_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:30:55.278547+00:00
-- url     : https://prove2.me/submissions/4a7a2b52-a763-433c-8b5f-0864c0e5d616

import Mathlib
import Definitions.hex_4b.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_NormOneUnitFixedPoints
import Definitions.hex_7c.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CountUOfRes
import Definitions.hex_75.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnitaryOrbitCounting
import Theorems.hex_0e.hex_5f.Thm_PI_OmLocU_NormOneUnitFixedPoints_normOne_of
import Theorems.hex_3d.hex_42.Thm_PI_OmLocU_Orb_orbAll_of_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.UnitaryOrbitCounting
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU.UnitaryOrbitCounting
theorem _root_.solution (a : ℕ) (Y : TupV (E := E) v n a) (hRes : PI.OmLocU.Red.ResAlg σ J ψ v)
    (hUN : PI.OmLocU.Orb.UnitNorm σ J ψ v Λ) : PI.OmLocU.OrbAll σ J ψ v Λ a Y :=
  PI.OmLocU.Orb.orbAll_of_norm σ J ψ v Λ a Y (PI.OmLocU.NormOneUnitFixedPoints.normOne_of σ J ψ v hRes) hUN
end PI.OmLocU.UnitaryOrbitCounting
