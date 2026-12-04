-- Prove2me | solution 1 for GlobalTheory.MatchUpProof.matchUp_of_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:21:26.856487+00:00
-- url     : https://prove2.me/submissions/aab5b3a3-35b1-4774-ab98-3a1598e99bd7

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_1a.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartW
import Definitions.hex_bd.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchUpOfTr
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MatchUpProof
namespace GlobalTheory.MatchUpProof
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Hk3.Core R F → ∀ SF, GlobalTheory.TrCopy.TRLev R F SF → MatchUp R SF := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F hC SF hTR c hE i

  have hHE := hC.models.HE
  unfold RealDat.models_HE at hHE
  obtain ⟨hinjE, hrngE, -⟩ := hHE

  have hHW := hC.models.HW
  unfold RealDat.models_HW at hHW
  obtain ⟨-, hrngW, -⟩ := hHW i (sg0 D A)

  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hE
  have hE' : TrCopy.partE R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 R.triv))
      (levChi _ (R.βY 0) (R.dat0 R.triv)) R.e0 SF c ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).2 ⟨R.HE.e x, Submodule.mem_inf.2 ⟨hx, ?_⟩, ?_⟩
    · have hmem : R.HE.e x ∈ LinearMap.range R.HE.e := LinearMap.mem_range_self _ x
      rw [hrngE] at hmem
      exact hmem
    · intro h0
      exact hx0 (hinjE (h0.trans (map_zero R.HE.e).symm))

  have hW' : TrCopy.partW R.θ (R.MW i (sg0 D A)) (levS _ (R.βW i) (R.datWp i R.triv))
      (levChi _ (R.βW i) (R.datWp i R.triv)) (R.eWf i (sg0 D A)) SF c ≠ ⊥ := by
    intro hbot
    apply hE'
    apply Submodule.rank_eq_zero.1
    rw [(hTR i).1 c]
    exact Submodule.rank_eq_zero.2 hbot

  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hW'
  obtain ⟨hyF, hyG⟩ := Submodule.mem_inf.1 hy
  have hyR : y ∈ LinearMap.range (R.HW i (sg0 D A)).e := by
    rw [hrngW]
    exact (Submodule.mem_inf.1 hyG).1
  obtain ⟨z, rfl⟩ := hyR
  refine (Submodule.ne_bot_iff _).2 ⟨z, ?_, ?_⟩
  · show (R.HW i (sg0 D A)).e z ∈ R.Wat i (sg0 D A) R.triv ⊓ _
    exact Submodule.mem_inf.2 ⟨hyG, hyF⟩
  · rintro rfl
    exact hy0 (map_zero _)
end GlobalTheory.MatchUpProof
