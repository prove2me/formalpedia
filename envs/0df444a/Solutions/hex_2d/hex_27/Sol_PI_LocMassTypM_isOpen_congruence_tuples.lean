-- Prove2me | solution 1 for PI.LocMassTypM.isOpen_congruence_tuples
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:40:50.966235+00:00
-- url     : https://prove2.me/submissions/9d67026b-aa70-417c-b772-f3019c640a28

import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
import Theorems.hex_19.hex_ee.Thm_PI_LocMassTypM_compl_congruence_tuples
import Theorems.hex_18.hex_55.Thm_PI_LocMassTypM_isCompact_Sg
import Theorems.hex_4f.hex_fa.Thm_LocMassOrdKv_isClosed_latLoc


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
    {g : ℕ} (hg : g.Prime) (hgv : (g : 𝓞 F) ∈ v.asIdeal) (a : ℕ) : IsOpen (P2 v Λ a) := by
  haveI : CompactSpace (Sg (E := E) v g a) := isCompact_iff_compactSpace.mp (isCompact_Sg v hg a)
  have hC : IsClosed {p : Sg (E := E) v g a × (Fin a → Fin n → Fv F v ⊗[F] E) |
      (∑ i, (p.1 : Fin a → Fv F v ⊗[F] E) i • p.2 i) ∈ latLoc (E := E) v Λ} := by
    refine (LocMassOrdKv.isClosed_latLoc (σ := σ) (J := J) (v := v) Λ hSD).preimage ?_
    exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
        ((continuous_apply i).comp continuous_snd)
  have himg : (P2 v Λ a)ᶜ = Prod.snd '' {p : Sg (E := E) v g a × (Fin a → Fin n → Fv F v ⊗[F] E) |
      (∑ i, (p.1 : Fin a → Fv F v ⊗[F] E) i • p.2 i) ∈ latLoc (E := E) v Λ} := by
    rw [compl_congruence_tuples v Λ hgv a]
    ext X
    constructor
    · rintro ⟨c, hc, hs⟩
      exact ⟨(⟨c, hc⟩, X), hs, rfl⟩
    · rintro ⟨⟨c, X'⟩, hs, rfl⟩
      exact ⟨c.1, c.2, hs⟩
  rw [← isClosed_compl_iff, himg]
  exact isClosedMap_snd_of_compactSpace _ hC
end PI.LocMassTypM
