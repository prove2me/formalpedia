-- Prove2me | solution 1 for Formalism.L2.Col.clPf_pat_mulL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:20:42.085727+00:00
-- url     : https://prove2.me/submissions/26ad0d57-b3fe-4dc4-a12a-1b2fbdbece2a

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Theorems.hex_40.hex_58.Thm_Formalism_L2_Col_clPf_beta_A
import Theorems.hex_b5.hex_bc.Thm_Formalism_L2_Col_clPf_beta_eps
import Theorems.hex_1f.hex_e6.Thm_Formalism_L2_Col_clPf_exists_of_sum
import Theorems.hex_68.hex_6a.Thm_Formalism_L2_Col_clPf_diag_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hr : k₀ + rS < r) (ht : 0 < t) {N A J : ℕ} (hA : A = r + J * t) (hAN : A ≤ N)
    {G X : ℕ → ℕ → k} (hG : clPfPat k₀ rS r t N N G) (hX : clPfPat k₀ rS r t N A X) :
    clPfPat k₀ rS r t N A (clPfMul N G X) := by
  have hrA : r ≤ A := by rw [hA]; omega
  unfold clPfPat at hG hX ⊢
  refine ⟨fun p' hp' => ?_, fun p p' hp hp' hne hZ => ?_⟩
  · exact clPf_diag_mul hr (by omega : r ≤ N) hG.1 hX.1
      (fun u hu hne h => (hG.2 p' u (by omega) hu (Ne.symm hne) h).2.1)
      (fun u hu hne h => (hX.2 u p' hu (by omega) hne h).2.1) hp'
  · obtain ⟨u, hu, hg, hx⟩ := clPf_exists_of_sum hZ
    by_cases hup : u = p
    · subst hup
      exact hX.2 u p' hp hp' hne hx
    by_cases hup' : u = p'
    · subst hup'
      have g := hG.2 p u hp hu hne hg
      exact ⟨clPf_beta_A hr ht hA hp' g.2.1, g.2.1, g.2.2⟩
    have g := hG.2 p u hp hu (Ne.symm hup) hg
    have x := hX.2 u p' hu hp' hup' hx
    have hb : betaExponentOfRanks k₀ rS r t p ≤ betaExponentOfRanks k₀ rS r t p' := le_trans g.2.1 x.2.1
    refine ⟨clPf_beta_A hr ht hA hp' hb, hb, ?_⟩
    rintro ⟨h1, h2⟩
    subst h1
    have hu0 : u ≠ k₀ + rS := fun h => g.2.2 ⟨h, h2⟩
    exact x.2.2 ⟨rfl, clPf_beta_eps hr h2 g.2.1 x.2.1 hu0⟩
end Formalism.L2.Col
