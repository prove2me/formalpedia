-- Prove2me | solution 1 for Formalism.L2.G.Cmp.mRatSpan_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:27:54.955199+00:00
-- url     : https://prove2.me/submissions/1d2fda59-0592-47bc-b3be-a1952a7999b5

import Definitions.hex_36.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanRec
import Definitions.hex_80.hex_4f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOf
import Theorems.hex_a9.hex_28.Thm_Formalism_L2_G_Cmp_delta_rat
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_49.hex_1b.Thm_Formalism_MainNotions_G_LatticeSystems_jd_add
import Theorems.hex_ed.hex_9c.Thm_Formalism_MainNotions_G_LatticeSystems_jd_decomp
import Theorems.hex_0d.hex_a1.Thm_Formalism_MainNotions_G_LatticeSystems_jd_fmem
import Theorems.hex_8d.hex_2d.Thm_Formalism_MainNotions_G_LatticeSystems_jd_mem
import Theorems.hex_fb.hex_90.Thm_Formalism_MainNotions_G_LatticeSystems_jd_reps
import Theorems.hex_80.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_jd_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} (G : GAtP p) {LL : Type} [Field LL] (e : LL →+* G.Kf)
namespace Formalism.L2.G.Cmp
theorem _root_.solution (h1 : G.TrivStab) (h2 : G.FinClasses) (hE : EquivSys G G.P.HtupW) (hA : RatActG G e)
    (hH : HRat G e) : MRatSpan G.P G.comp e G.M := by
  classical
  unfold MRatSpan
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  · intro F hF
    obtain ⟨reps, hR⟩ := jd_reps G h2
    rw [jd_decomp G h1 reps hR G.P.HtupW F hF]
    refine Submodule.sum_mem _ (fun r hr => ?_)
    have hL := hR.1 r hr
    have hmem : F r.1 r.2 ∈ G.P.HtupW r.2 := ((jd_fmem G _ F).1 hF r.1).1 r.2 hL
    suffices key : ∀ ξ ∈ Submodule.span G.O {ξ | ξ ∈ G.P.HtupW r.2 ∧ RatX G e ξ},
        delta G r.1 r.2 ξ ∈ Submodule.span G.O
          (cmpF G.P G.comp e G.M '' intLL G.P G.comp e G.M) from key _ (hH r.2 hL hmem)
    intro ξ hξ
    induction hξ using Submodule.span_induction with
    | mem ξ hξ =>
      obtain ⟨hξW, hξR⟩ := hξ
      have hD := jd_mem G h1 _ hE r.1 r.2 hL ξ hξW
      exact Submodule.subset_span
        ⟨⟨delta G r.1 r.2 ξ, ⟨Submodule.subset_span hD, delta_rat G e hA r.1 r.2 ξ hξR⟩⟩, hD, rfl⟩
    | zero =>
      have h0 : delta G r.1 r.2 0 = 0 := by
        have h3 := jd_smul G r.1 r.2 0 0
        rwa [zero_smul, zero_smul] at h3
      rw [h0]
      exact Submodule.zero_mem _
    | add ξ η _ _ hξ hη =>
      rw [jd_add]
      exact Submodule.add_mem _ hξ hη
    | smul a ξ _ hξ =>
      rw [jd_smul]
      exact Submodule.smul_mem _ a hξ
end Formalism.L2.G.Cmp
