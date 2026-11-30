-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.stepLevel0_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:46:37.716021+00:00
-- url     : https://prove2.me/submissions/ba344c35-80b5-4e60-86fe-80d5d31011ed

import Definitions.hex_7e.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrCore
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Theorems.hex_91.hex_e3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_loc_cong
import Theorems.hex_3b.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_natCast_smul_mem
import Theorems.hex_31.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_loc_stab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
open Formalism.L2.Herm
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
theorem _root_.solution {hc : CMData F E} {S : HSpace E} {gp : Fin 2 → ℕ} {Lb : Submodule (𝓞 E) (Fin S.rank → E)}
    (hsd : dualL hc S Lb = Lb) (lev : StepLevel0 hc S gp Lb) (T : ℕ) (k : GL (Fin S.rank) 𝒜) (hkU : k ∈ UAf hc S)
    (hst : ∀ u, u ∈ hat F Lb ↔ (k : Matrix (Fin S.rank) (Fin S.rank) 𝒜) *ᵥ u ∈ hat F Lb)
    (hcg : ∀ u ∈ hat F (dualL hc S Lb), ∃ z ∈ hat F (dualL hc S Lb),
      (k : Matrix (Fin S.rank) (Fin S.rank) 𝒜) *ᵥ u - u = ((T * gp 0 * gp 1 : ℕ) : 𝒜) • z) :
    k ∈ lev.U := by
  rw [lev.U_eq]
  refine ⟨hkU, fun v => ?_⟩
  have hlev : bc (prV (E := E) v) k ∈ levelVL hc.sig S.gram v Lb :=
    Subgroup.mem_inf.2 ⟨afsplit_bc_mem hc.sig S.gram v k hkU, fun x => loc_stab v k hst x⟩
  rw [hsd] at hcg
  by_cases hg0 : (gp 0 : 𝓞 F) ∈ v.asIdeal
  · refine lev.Uloc_g 0 v hg0 _ ⟨hlev, fun y hy => ?_⟩
    obtain ⟨z, hz, hze⟩ := loc_cong v k _ hcg y hy
    refine ⟨((T * gp 1 : ℕ) : E ⊗[F] v.adicCompletion F) • z, natCast_smul_mem v _ hz, ?_⟩
    rw [hze, smul_smul]
    congr 1
    push_cast; ring
  by_cases hg1 : (gp 1 : 𝓞 F) ∈ v.asIdeal
  · refine lev.Uloc_g 1 v hg1 _ ⟨hlev, fun y hy => ?_⟩
    obtain ⟨z, hz, hze⟩ := loc_cong v k _ hcg y hy
    refine ⟨((T * gp 0 : ℕ) : E ⊗[F] v.adicCompletion F) • z, natCast_smul_mem v _ hz, ?_⟩
    rw [hze, smul_smul]
    congr 1
    push_cast; ring
  rw [lev.Uloc_hyp v hg0 hg1]
  exact hlev
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
