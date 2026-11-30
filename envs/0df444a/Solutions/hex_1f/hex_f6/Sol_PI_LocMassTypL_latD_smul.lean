-- Prove2me | solution 1 for PI.LocMassTypL.latD_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:26:55.837204+00:00
-- url     : https://prove2.me/submissions/618f7799-36fa-419d-9964-a6293a2e503b

import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Definitions.hex_36.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LatBasis
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff
import Theorems.hex_20.hex_b2.Thm_PI_LocMassTypL_oevD_mul
import Theorems.hex_8b.hex_f0.Thm_PI_LocMassTypL_hR_smulL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
  PI.LocMassTypW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v) {n : ℕ}
include D
namespace PI.LocMassTypL
theorem _root_.solution {J : Matrix (Fin n) (Fin n) E} {Λ : Set (Fin n → E)} (hSD : IsSDLoc σ J v Λ)
    {c : Fv F v ⊗[F] E} (hc : c ∈ OEv (E := E) v) {w : Fin n → Fv F v ⊗[F] E}
    (hw : w ∈ latLoc (E := E) v Λ) : c • w ∈ latLoc (E := E) v Λ := by
  refine (hSD (c • w)).2 fun x hx => ?_
  rw [hR_smulL]
  exact oevD_mul D hc ((hSD w).1 hw x hx)
end PI.LocMassTypL
