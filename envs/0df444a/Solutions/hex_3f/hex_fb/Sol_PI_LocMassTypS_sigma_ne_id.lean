-- Prove2me | solution 1 for PI.LocMassTypS.sigma_ne_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:23:01.858835+00:00
-- url     : https://prove2.me/submissions/54a18eeb-35f9-4f50-8475-708d14e50ab2

import Definitions.hex_a9.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SatSplit
import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_41.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitA
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
open scoped TensorProduct
open PI.LocMassTypW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F))
attribute [local instance] LocMassOrdSF.finDim_FE
namespace PI.LocMassTypS
theorem _root_.solution (hCM : IsCMExt F E σ) : ∃ y, σ y ≠ y := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨τ⟩ := (inferInstance : Nonempty (E →+* ℂ))
  have hR : ComplexEmbedding.IsReal τ := by
    rw [ComplexEmbedding.isReal_iff]
    ext x
    rw [ComplexEmbedding.conjugate_coe_eq]
    have := hCM.2.2.2 τ x
    rw [hcon x] at this
    exact this.symm
  have hc := hCM.2.1.isComplex (InfinitePlace.mk τ)
  exact (InfinitePlace.not_isReal_iff_isComplex.2 hc) ⟨τ, hR, rfl⟩
end PI.LocMassTypS
