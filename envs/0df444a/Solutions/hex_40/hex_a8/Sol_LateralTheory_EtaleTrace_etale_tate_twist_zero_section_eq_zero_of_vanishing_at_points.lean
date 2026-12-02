-- Prove2me | solution 1 for LateralTheory.EtaleTrace.etale_tate_twist_zero_section_eq_zero_of_vanishing_at_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:43:11.138981+00:00
-- url     : https://prove2.me/submissions/80a70d54-0822-45aa-9037-e0961f52b8e2

import Definitions.hex_a6.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionsDeterminedByPointsOfProper
import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
import Definitions.hex_d3.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsGlueOfForgetIsSheaf
import Definitions.hex_40.hex_56.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionConstantOnPointsOfConnected
import Theorems.hex_b0.hex_d7.Thm_LateralTheory_EtaleTrace_q_nsmul
import Theorems.hex_e5.hex_d1.Thm_LateralTheory_EtaleTrace_res_comp
import Theorems.hex_2a.hex_bb.Thm_LateralTheory_EtaleTrace_res_nsmul
import Theorems.hex_13.hex_4e.Thm_P2M_LateralTheory_EtaleTrace_res_zero__95537f891874
import Theorems.hex_de.hex_a2.Thm_LateralTheory_EtaleTrace_primK
import Theorems.hex_4f.hex_e7.Thm_LateralTheory_EtaleFoundations_etale_sheaf_sections_glue_of_forget_isSheaf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace
namespace LateralTheory.EtaleTrace
theorem _root_.solution (hT : LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.TwLoc) (hC : PtCov) (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k]
    (hl : (l : k) ≠ 0) (j : ℕ) {X : Scheme.{0}} (p : X ⟶ S k) (hp : IsProper p) (s : Sec (tw (l ^ j) 0) X)
    (h : ∀ y : Pt p, Sec.res y.1 s = 0) : s = 0 := by
  haveI : NeZero (l ^ j) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have hq : ((l ^ j : ℕ) : k) ≠ 0 := by push_cast; exact pow_ne_zero _ hl
  obtain ⟨ζ0⟩ := primK k (l ^ j) hq
  let φ : k →+* Γ(X, ⊤) := (p.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  obtain ⟨Sv, hSv, hSs⟩ := (hT (l ^ j) 0).1 X (ζ0.map φ) s
  obtain ⟨T, hTm, hTs⟩ := hC k p hp Sv hSv
  refine (EtaleFoundations.etale_sheaf_sections_glue_of_forget_isSheaf (ZMod (l ^ j)) (tw (l ^ j) 0) X).1 s 0 ⟨T, hTm, fun V g hg => ?_⟩
  obtain ⟨U, g', hh, hg', rfl, w, hw⟩ := hTs V g hg
  obtain ⟨c, hc⟩ := hSs U g' hg'
  have h0 : Sec.res g' s = 0 := by
    have e1 : Sec.res w (Sec.res g' s) = 0 := by
      rw [← res_comp]
      exact h ⟨w ≫ g', by rw [Category.assoc]; exact hw⟩
    rw [hc] at e1 ⊢
    rw [res_nsmul, (hT (l ^ j) 0).2.2] at e1
    obtain ⟨m, rfl⟩ := (hT (l ^ j) 0).2.1 (S k) _ c e1
    rw [mul_comm]
    first
      | (rw [mul_nsmul, q_nsmul, nsmul_zero])
      | (rw [mul_nsmul', q_nsmul, nsmul_zero])
      | (rw [mul_nsmul', q_nsmul, smul_zero])
      | (rw [mul_nsmul, q_nsmul, smul_zero])
  rw [res_comp, h0, res_zero', res_zero']
end LateralTheory.EtaleTrace
