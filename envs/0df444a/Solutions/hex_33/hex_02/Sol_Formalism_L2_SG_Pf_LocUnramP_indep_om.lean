-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramP.indep_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:18.267909+00:00
-- url     : https://prove2.me/submissions/dae215f9-d872-4ef0-90c7-b28b09b8e055

import Mathlib
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
end Formalism.L2.SG.Pf.LocUnramP
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
private theorem algebraMap_Fp_Ep_injective : Function.Injective (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep) := by
  haveI : Nontrivial (D.s.atP p).Ep := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    haveI := hn
    have h := (D.s.atP p).rank
    rw [Module.finrank_zero_of_subsingleton] at h
    exact absurd h (by norm_num)
  exact (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep).injective
private theorem linearIndependent_one_omega_of_cj_ne (ω : (D.s.atP p).Ep) (hne : (D.s.atP p).cj ω ≠ ω) :
    LinearIndependent (D.s.atP p).Fp ![(1 : (D.s.atP p).Ep), ω] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  by_cases ht : t = 0
  · subst ht
    refine ⟨?_, rfl⟩
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one] at h
    exact algebraMap_Fp_Ep_injective p (h.trans (map_zero _).symm)
  · exfalso
    apply hne
    have h2 : t • ω = -(s • (1 : (D.s.atP p).Ep)) := eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact h)
    have hω : ω = algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (-(t⁻¹ * s)) := by
      calc ω = t⁻¹ • (t • ω) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (-(t⁻¹ * s)) := by
          rw [h2, smul_neg, smul_smul, Algebra.algebraMap_eq_smul_one, neg_smul]
    rw [hω, AlgEquiv.commutes]
end Formalism.L2.SG.Pf.LocUnramP
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
section Om
variable (θ : D.host.E) (c tr nm : 𝓞 D.host.F)
end Om
end Formalism.L2.SG.Pf.LocUnramP
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
end Formalism.L2.SG.Pf.LocUnramP
namespace Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
end Formalism.L2.SG.Pf.LocUnramP
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
variable (θ : D.host.E) (c tr nm : 𝓞 D.host.F)
namespace Formalism.L2.SG.Pf.LocUnramP
theorem _root_.solution (hne : (D.s.atP p).cj ((D.s.atP p).ιE θ) ≠ (D.s.atP p).ιE θ) :
    LinearIndependent (D.s.atP p).Fp ![(1 : (D.s.atP p).Ep), (D.s.atP p).ιE θ] := linearIndependent_one_omega_of_cj_ne p _ hne
end Formalism.L2.SG.Pf.LocUnramP
