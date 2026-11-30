-- Prove2me | solution 1 for PI.LocMassTypM.measurableSet_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:54:52.185968+00:00
-- url     : https://prove2.me/submissions/6764ae46-1dee-4208-bf74-e0569e41bfa5

import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
import Theorems.hex_2d.hex_27.Thm_PI_LocMassTypM_isOpen_congruence_tuples
import Theorems.hex_73.hex_c8.Thm_PI_LocMassTypM_isClosed_lattice_tuples
import Theorems.hex_d7.hex_8c.Thm_PI_LocMassTypM_isPrim_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypM
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
open PI.LocMassTypW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] t2Space_fv_tensorProduct sc_tensV lc_tensV borel_tensV
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.LocMassTypM
theorem _root_.solution (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (hSD : IsSDLoc σ J v Λ)
    {g : ℕ} (hg : g.Prime) (hgv : (g : 𝓞 F) ∈ v.asIdeal) (a : ℕ) :
    MeasurableSet {X : Fin a → Fin n → Fv F v ⊗[F] E | IsPrim v Λ X} := by
  rw [isPrim_eq]
  exact (isClosed_lattice_tuples v Λ σ J hSD a).measurableSet.inter (isOpen_congruence_tuples v Λ σ J hSD hg hgv a).measurableSet
end PI.LocMassTypM
