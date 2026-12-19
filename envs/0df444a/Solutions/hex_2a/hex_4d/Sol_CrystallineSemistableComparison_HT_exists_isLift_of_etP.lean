-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.exists_isLift_of_etP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T08:24:40.045103+00:00
-- url     : https://prove2.me/submissions/b7e81384-c16c-4e06-b142-e627c0d16180

import Mathlib
import Definitions.hex_a9.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CmpPutrNe
import Definitions.hex_8c.hex_07.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ReductionCommutesTMor
import Definitions.hex_0b.hex_a5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EpsTA
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_b6.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubsingletonH
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
import Definitions.hex_3e.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_AtlasOf
import Definitions.hex_e5.hex_cd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ExistsIsLiftOfEtP
import Theorems.hex_bd.hex_09.Thm_CrystallineSemistableComparison_HT_lvl_M
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Theorems.hex_56.hex_e7.Thm_P2M_CrystallineSemistableComparison_HT_Red_cr_pull_eq__ae83e8c4a4bb
import Theorems.hex_ab.hex_ea.Thm_CrystallineSemistableComparison_pull_pull
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris
import Theorems.hex_be.hex_51.Thm_GlobalTheory_DeRham_GrpMor_pull_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_52.hex_b1.Thm_CrystallineSemistableComparison_HT_Red_sub_mulSub
import Theorems.hex_4e.hex_02.Thm_CrystallineSemistableComparison_HT_Red_mulSub_mulTo
import Theorems.hex_5b.hex_b5.Thm_CrystallineSemistableComparison_HT_Red_tt_mul
import Theorems.hex_e5.hex_50.Thm_CrystallineSemistableComparison_HT_Ex_eq_of
import Theorems.hex_0f.hex_6b.Thm_CrystallineSemistableComparison_HT_Red_om_sh
import Theorems.hex_bf.hex_a0.Thm_CrystallineSemistableComparison_HT_Red_reduction_commutes_tMor
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull

/- Private copy of P2M_CrystallineSemistableComparison_HT_Red___red_8150f716df38 with its own proof. -/
section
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris Formalism.Per6
universe w w' v u v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.Red
open CH PAlg B
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)
namespace CrystallineSemistableComparison.HT.Red
private theorem _root_.CrystallineSemistableComparison.HT.Red.β_red (r n j : ℕ) (x : H (pdS (Lc F κ false (n + 1)) ((base l).cris (n + 1)) r).fn j) :
    (βMorF F κ r n).pull j ((pdOm (SH.redM F κ false n) (RingHom.id _) (red_cris _ n.le_succ) r).pull j x) =
      (redT (F.pt κ) r n).pull j ((βMorF F κ r (n + 1)).pull j x) :=
  ((pull_pull (RingHom.id _) (pdOm (SH.redM F κ false n) (RingHom.id _) (red_cris _ n.le_succ) r) (βMorF F κ r n) j x).trans
    (cr_pull_eq' r ((βMorF F κ r (n + 1)).comp (redT (F.pt κ) r n))
      ((pdOm (SH.redM F κ false n) (RingHom.id _) (red_cris _ n.le_succ) r).comp (βMorF F κ r n)) (redTh F κ n)
      (fun f x => PdOk.red_acr (pdOk_hom f.1.hom) n.le_succ x) (fun T x => rfl) j x).symm).trans
    (pull_pull (RingHom.id _) (βMorF F κ r (n + 1)) (redT (F.pt κ) r n) j x).symm
end CrystallineSemistableComparison.HT.Red
end
end

/- Private copy of P2M_CrystallineSemistableComparison_HT_Red___sh_0d4a93d6a22d with its own proof. -/
section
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris Formalism.Per6
universe w w' v u v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.Red
open CH PAlg B
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)
namespace CrystallineSemistableComparison.HT.Red
private theorem _root_.CrystallineSemistableComparison.HT.Red.β_sh (ht : TFil l) {r r' : ℕ} (k : ℕ) (e : r + k = r') (n j : ℕ) (x : H (pdS (Lc F κ false n) ((base l).cris n) r).fn j)
    (y : MH (F.pt κ) n j) (h : (βMorF F κ r n).pull j x = (tMor ht (F.pt κ) r n).pull j y) :
    (βMorF F κ r' n).pull j ((pdSh (Lc F κ false n) ((base l).cris n) (ht (base l) n) k e).pull j x) =
      (tMor ht (F.pt κ) r' n).pull j y :=
  (sub_mulSub (βMor F κ false n) (tA l ^ k) _ _ _ _ _ _ _ (tt_mul ht (F.pt κ) k e n) j x).trans
    ((congrArg ((mulSub (tA l ^ k) (TT (F.pt κ) r n) (TT (F.pt κ) r' n) (tt_mul ht (F.pt κ) k e n)).pull j) h).trans
      (mulSub_mulTo (tA l ^ r) (tA l ^ k) (tA l ^ r') (by rw [← e, add_comm, pow_add]) _ _ _ _ _ j y))
end CrystallineSemistableComparison.HT.Red
end
end

/- Private copy of CrystallineSemistableComparison.HT.Ex.fam_ex with its own proof. -/
section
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg B
variable {l : ℕ} [Fact l.Prime]
open CrystallineSemistableComparison.HT.Ex
variable {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) (ht : TFil l)
namespace CrystallineSemistableComparison.HT.Ex
private theorem _root_.CrystallineSemistableComparison.HT.Ex.fam_ex {N j : ℕ} (h : ∀ n, Lvl F κ ht N j n) (y : ∀ n, MH (F.pt κ) n j)
    (hy : ∀ n, (MSys (F.pt κ) j).r n (y (n + 1)) = y n) :
    ∃ x : ∀ n, H (pdS (Lc F κ false n) ((base l).cris n) (N + N)).fn j,
      (∀ n, (pdOm (SH.redM F κ false n) (RingHom.id _) (red_cris _ n.le_succ) (N + N)).pull j (x (n + 1)) = x n) ∧
      ∀ n, (βMorF F κ (N + N) n).pull j (x n) = (tMor ht (F.pt κ) (N + N) n).pull j (y n) :=
  (Classical.axiomOfChoice fun n => (h n).2 (y n)).elim fun x hx =>
    ⟨fun n => (pdSh (Lc F κ false n) ((base l).cris n) (ht (base l) n) N (rfl : N + N = N + N)).pull j (x n),
      fun n => (Red.om_sh (SH.redM F κ false n) (red_cris _ n.le_succ) (ht (base l) (n + 1)) (ht (base l) n) N rfl j (x (n + 1))).trans
        (eq_of F κ ht (h n) N _ _ ((Red.β_red F κ N n j (x (n + 1))).trans
          ((congrArg ((Red.redT (F.pt κ) N n).pull j) (hx (n + 1))).trans ((Red.reduction_commutes_tMor ht (F.pt κ) N n j (y (n + 1))).trans
            ((congrArg ((tMor ht (F.pt κ) N n).pull j) (hy n)).trans (hx n).symm))))),
      fun n => Red.β_sh F κ ht N rfl n j (x n) (y n) (hx n)⟩
end CrystallineSemistableComparison.HT.Ex
end
end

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg B
variable {l : ℕ} [Fact l.Prime]
variable {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (ht : TFil l) {e : E.EtFam l K}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (he : EtP e) : ∀ M : Model l K, M.Sm → ∀ j, ∃ r, ∀ v : M.T j, ∃ x, IsLift ht e r v x := fun M hM j =>
  (lvl_M ht hM j).elim fun N hN => ⟨N + N, fun v =>
    Ex.fam_ex (schFn M.p) (okToOC l K) ht hN (fun n => e M n j (v.lev n))
      fun n => (he.good.red M n j _).trans (congrArg (e M n j) (v.2 n))⟩
end CrystallineSemistableComparison.HT
set_option allowUnsafeReducibility true in
attribute [local instance_reducible] solution
