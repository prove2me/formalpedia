-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntSh.locShapeL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:42:08.169173+00:00
-- url     : https://prove2.me/submissions/8cfb1fe1-976f-4711-b1e1-976ab905b717

import Mathlib
import Definitions.hex_83.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfSk
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Theorems.hex_b6.hex_a5.Thm_Formalism_L2_SG_Pf_StabIntSh_locMem_iff
import Theorems.hex_a2.hex_9c.Thm_Formalism_L2_SG_Pf_StabIntSh_locMem_sub
import Theorems.hex_93.hex_7e.Thm_Formalism_L2_SG_Pf_StabIntSh_locMem_conj
import Theorems.hex_da.hex_6a.Thm_Formalism_L2_SG_Pf_StabIntSh_locMem_qd_of
import Theorems.hex_c5.hex_fb.Thm_Formalism_L2_SG_Pf_StabIntSh_intLow_iff_L
import Theorems.hex_76.hex_8e.Thm_Formalism_L2_SG_Pf_StabIntSh_intUp_iff_L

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
include δ M hA
omit δ M hA p
namespace Formalism.L2.SG.Pf.StabIntSh
theorem _root_.solution : LocShapeL D := by
  intro δ M p hA hs a b ha hb
  rw [intLow_iff_L δ M hA p hs ha hb, intUp_iff_L δ M hA p hs ha hb]
  constructor
  · rintro ⟨h1, h2⟩ i j hji
    have hk : i.val - j.val ≤ D.R.rS := by have := i.isLt; omega
    have m1 := (locMem_iff δ M hA p hk (a i j)).2 (h1 i j hji)
    have m2 := (locMem_iff δ M hA p hk (bt D b j i)).2 (h2 i j hji)
    exact ⟨m1, m2, locMem_qd_of δ M hA p hs _ (locMem_sub δ M hA p _ m1 (locMem_conj δ M hA p hk m2))⟩
  · intro h
    exact ⟨fun i j hji => (locMem_iff δ M hA p (by have := i.isLt; omega) _).1 (h i j hji).1,
      fun i j hji => (locMem_iff δ M hA p (by have := i.isLt; omega) _).1 (h i j hji).2.1⟩
end Formalism.L2.SG.Pf.StabIntSh
