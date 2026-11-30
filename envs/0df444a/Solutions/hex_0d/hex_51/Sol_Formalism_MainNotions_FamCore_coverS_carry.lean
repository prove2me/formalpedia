-- Prove2me | solution 1 for Formalism.MainNotions.FamCore.coverS_carry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:45:07.619425+00:00
-- url     : https://prove2.me/submissions/8735222d-f3a9-4470-a3c9-9cbe98620b7a

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions
namespace FamCore
theorem _root_.solution {eps : ℝ} (Fm : FamCore eps) (x : ℝ) (hx : Fm.x1 < x) (i0 : Fm.Ix x) (av bv : ℕ → ℤ)
    (hc : ∀ t : (Fm.D x i0).host.TT, (Fm.L x i0).aT t = av (t : (Fm.D x i0).R.A).val ∧
      (Fm.L x i0).bT t = bv (t : (Fm.D x i0).R.A).val)
    (u0 : ℕ) (hu : u0 < (Fm.D x i0).R.n) :
    ∃ i : Fm.Ix x, (Fm.D x i).host.u0.val = u0 ∧
      ∀ t : (Fm.D x i).host.TT, (Fm.L x i).aT t = av (t : (Fm.D x i).R.A).val ∧
        (Fm.L x i).bT t = bv (t : (Fm.D x i).R.A).val := by
  classical
  obtain ⟨i, hi, hag⟩ := Fm.coverS x hx i0 u0 hu
  refine ⟨i, hi, fun t => ?_⟩
  have hv : (t : (Fm.D x i).R.A).val ∈ Fm.TTn x := by
    rw [← Fm.TT_eq x i]
    exact Finset.mem_image_of_mem _ t.2
  rw [← Fm.TT_eq x i0] at hv
  obtain ⟨t0, ht0, he⟩ := Finset.mem_image.1 hv
  obtain ⟨h1, h2⟩ := hag t ⟨t0, ht0⟩ he.symm
  obtain ⟨h3, h4⟩ := hc ⟨t0, ht0⟩
  rw [h1, h2, h3, h4]
  exact ⟨by rw [he], by rw [he]⟩
end FamCore
end Formalism.MainNotions
