-- Prove2me | solution 1 for PI.LocMassTypW.kv_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:23:16.487261+00:00
-- url     : https://prove2.me/submissions/25329b37-f0cc-4e49-b96f-6c56da6fe538

import Definitions.hex_94.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxLin
import Definitions.hex_6a.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxGrp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
  {Λ : Set (Fin n → E)}
namespace PI.LocMassTypW
theorem _root_.solution {a : HA (Fv F v) σ J} (ha : a ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v) :
    a⁻¹ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v :=
  Subgroup.inv_mem (Kloc (E := E) v Λ) ha
end PI.LocMassTypW
