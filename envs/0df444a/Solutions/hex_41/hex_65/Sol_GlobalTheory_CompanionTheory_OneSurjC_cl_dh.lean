-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.cl_dh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:46:22.568877+00:00
-- url     : https://prove2.me/submissions/dc3a706c-0887-4d6b-8319-2d2a45e579df

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_68.hex_d1.Thm_GlobalTheory_CompanionTheory_OneSurjC_cls_sum
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution (A : Sy.{w} R ι) (a p : ℕ) (x : (colK A p).X a) (hx : ∀ i, (A.K (ent i)).d a (x i) = 0)
    (h' : ∀ t, (A.K (ent t)).d a (((A.term a).cech.d p x) t) = 0) :
    cl A a (p + 1) ((A.term a).cech.d p x) h' = (A.coh a).cech.d p (cl A a p x hx) := by
  funext t
  have hv : ∀ k : Fin (p + 2), (A.K (ent t)).d a ((A.res (ent_comp t k.succAbove)).f a (x (t ∘ k.succAbove))) = 0 := fun k => by
    rw [(A.res _).comm, hx, map_zero]
  have e1 : ((A.term a).cech.d p x) t = ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • (A.res (ent_comp t k.succAbove)).f a (x (t ∘ k.succAbove)) := by
    rw [Cos.d_apply, Finset.sum_apply]
    rfl
  have e2 : (A.coh a).cech.d p (cl A a p x hx) t = ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • (A.K (ent t)).cls _ (hv k) := by
    rw [Cos.d_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply]
    congr 1
  rw [e2]
  change (A.K (ent t)).cls _ (h' t) = _
  simp only [e1]
  exact cls_sum _ _ hv _
end GlobalTheory.CompanionTheory.OneSurjC
