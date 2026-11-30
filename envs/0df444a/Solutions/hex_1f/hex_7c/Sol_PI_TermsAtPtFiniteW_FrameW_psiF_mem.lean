-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.FrameW.psiF_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:28:53.729162+00:00
-- url     : https://prove2.me/submissions/2235a390-0569-45f5-ab6e-4ff66d8bcf98

import Mathlib
import Definitions.hex_11.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameL
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_94.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameOp
import Theorems.hex_bf.hex_bb.Thm_PI_TermsAtPtFiniteW_FrameW_sum_sub_delta
import Theorems.hex_67.hex_e0.Thm_PI_TermsAtPtFiniteW_HeisW_smul_memO
import Theorems.hex_4b.hex_14.Thm_PI_TermsAtPtFiniteW_LeviW_psiF_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.FrameW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.TermsAtPtFiniteW.HeisW
  PI.TermsAtPtFiniteW.LeviW
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.TermsAtPtFiniteW.FrameW
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (e f : Fin r → S.V) (U U' : Matrix (Fin r) (Fin r) E) (m : E)
    (hm : star m = m) (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ o : 𝓞 E, (o : E) = S.hT x y)
    (he : ∀ c, e c ∈ Λ) (hf : ∀ c, m • f c ∈ Λ)
    (hU : ∀ c a, ∃ o : 𝓞 E, (o : E) * m = U c a - if c = a then 1 else 0)
    (hU' : ∀ c a, ∃ o : 𝓞 E, (o : E) * m = U' c a - if c = a then 1 else 0)
    {v : S.V} (hv : v ∈ Λ) : psiF e f U U' v ∈ Λ := by
  rw [psiF_apply]
  refine Λ.add_mem (Λ.add_mem hv ?_) ?_
  · refine Submodule.sum_mem _ fun a _ => ?_
    rw [sum_sub_delta, Finset.smul_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    obtain ⟨o, ho⟩ := hU c a
    rw [← ho, smul_smul]
    refine smul_memO Λ ?_ (he c)
    obtain ⟨o2, h2⟩ := hint _ (hf a) _ hv
    have hmf : S.hT (m • f a) v = m * S.hT (f a) v := by
      rw [LinearMap.map_smulₛₗ₂, starRingEnd_apply, hm, smul_eq_mul]
    refine ⟨o2 * o, ?_⟩
    have : ((o2 * o : 𝓞 E) : E) = (o2 : E) * (o : E) := rfl
    rw [this, h2, hmf]
    ring
  · refine Submodule.sum_mem _ fun a _ => ?_
    rw [sum_sub_delta, Finset.smul_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    obtain ⟨o, ho⟩ := hU' c a
    rw [← ho]
    have : S.hT (e a) v • ((o : E) * m) • f c = (S.hT (e a) v * o) • (m • f c) := by
      rw [smul_smul, smul_smul, mul_assoc]
    rw [this]
    refine smul_memO Λ ?_ (hf c)
    obtain ⟨o2, h2⟩ := hint _ (he a) _ hv
    exact ⟨o2 * o, by rw [← h2]; rfl⟩
end PI.TermsAtPtFiniteW.FrameW
