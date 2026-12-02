-- Prove2me | solution 1 for UpperTheory.Gal.TranscendenceTraces.nwtOpen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:38:06.222151+00:00
-- url     : https://prove2.me/submissions/a3349bf8-c0fd-41c0-904c-1714da4b63d4

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_74.hex_c1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PNwtOpen
import Theorems.hex_0a.hex_0a.Thm_UpperTheory_Gal_TranscendenceTraces_pt_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces
namespace UpperTheory.Gal.TranscendenceTraces
theorem _root_.solution :
    WtBC → MultBC → GenBasic → NwtOpen := by
  intro hw hm hg Z S p w A _ hp
  obtain ⟨hwt, hgen⟩ := hp
  refine ⟨hw A.v A.r p A.u w A.pb hwt, ?_⟩
  intro Ω _ _ z hz
  have hsq : (z ≫ A.v) ≫ p = (z ≫ A.r) ≫ A.u := by
    rw [Category.assoc, Category.assoc, A.pb.w]
  have hz' : GenPt (pt ((z ≫ A.v) ≫ p)) := by
    rw [hsq, pt_comp]
    exact (hg.2.1 A.u (pt (z ≫ A.r))).mpr hz
  rw [hm A.v A.r p A.u A.pb]
  exact hgen Ω (z ≫ A.v) hz'
end UpperTheory.Gal.TranscendenceTraces
