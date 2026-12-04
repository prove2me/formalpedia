-- Prove2me | solution 1 for Formalism.IndefR.Eqv.f_embI_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:17:26.748767+00:00
-- url     : https://prove2.me/submissions/c3061d3f-f46d-4461-839f-8f6be9db2238

import Definitions.hex_0f.hex_b1.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedTheta
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
import Theorems.hex_d5.hex_48.Thm_Formalism_IndefR_Eqv_symplO_embI_embI
import Theorems.hex_a2.hex_2a.Thm_Formalism_IndefR_Eqv_embI_add
import Theorems.hex_00.hex_d3.Thm_Formalism_IndefR_Eqv_embI_rat
import Theorems.hex_0f.hex_fa.Thm_Formalism_IndefR_Fin_symplOH_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) {r : ℕ}
    {C : Matrix (Fin T.rank) (Fin r) D.host.E} (hC : IsIsoFrame T C) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (γ : ratMx D r S.rank) (a : Mx D r S.rank) : f (embI S T C (γ +ᵥ a)) = f (embI S T C a) := by
  obtain ⟨g, hg⟩ := γ.2
  have hγ : (γ : Mx D r S.rank) = g.map (incA D) := hg.symm
  show f (embI S T C ((γ : Mx D r S.rank) + a)) = f (embI S T C a)
  rw [embI_add, hγ, embI_rat S T C g, hf.quasi]
  have h0 : symplOH S T (ratW T S (C * g)) (embI S T C a) = 0 := by
    rw [← embI_rat S T C g]
    have h2 := Formalism.IndefR.Fin.symplOH_two S T (embI S T C (g.map (incA D))) (embI S T C a)
    rw [symplO_embI_embI S T hC] at h2
    rw [← one_smul D.host.F (symplOH S T _ _), ← inv_mul_cancel₀ (two_ne_zero (α := D.host.F)),
      mul_smul, two_smul, h2, smul_zero]
  rw [h0, neg_zero, AddChar.map_zero_eq_one, one_mul]
end Formalism.IndefR.Eqv
