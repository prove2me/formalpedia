-- Prove2me | solution 1 for LateralTheory.E.ChaseBPf.liftR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T20:42:11.17078+00:00
-- url     : https://prove2.me/submissions/a2f5d938-8500-4c4f-a141-6e1e908f4fdc

import Definitions.hex_01.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction_StepKOf
import Definitions.hex_00.hex_e1.Def_Development_EtaleCohomology_EtaleSheaves_ChaseBPf
import Theorems.hex_d2.hex_ae.Thm_LateralTheory_E_ChaseBPf_pc
import Theorems.hex_bd.hex_66.Thm_LateralTheory_E_ChaseBPf_rL_rD
import Theorems.hex_52.hex_cd.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rD___62590739c502
import Theorems.hex_6f.hex_cb.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rL___e90166880b38

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] LateralTheory.E.ChaseBPf.rL_rD

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf LateralTheory.E.StepKPf
  LateralTheory.E.StepKPf.ChasePf
open LateralTheory LateralTheory.E LateralTheory.E.ChaseBPf
variable {J : Type} [SmallCategory J]
namespace LateralTheory.E.ChaseBPf
theorem _root_.solution {D : J ⥤ Scheme.{0}} (c : Cone D) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U : X.Opens) {q : ℕ}
    {n i : ℤ} {k1 l : J} (f1 : k1 ⟶ j0) (a1 : Ht q (sch.obj (lv D e U f1).toScheme) n i) (g1 : l ⟶ k1) (φ : l ⟶ j0)
    (h : g1 ≫ f1 = φ) : ∃ a' : Ht q (sch.obj (lv D e U φ).toScheme) n i,
      pull _ (sch.map (rL c e U φ)) _ _ a' = pull _ (sch.map (rL c e U f1)) _ _ a1 := by
  subst h
  exact ⟨pull _ (sch.map (rD D e U f1 g1)) _ _ a1, by rw [← pc, rL_rD]⟩
end LateralTheory.E.ChaseBPf
