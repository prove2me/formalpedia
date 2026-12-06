-- Prove2me | solution 1 for GlobalTheory.ThmBFromScal.pThmB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:41:32.47007+00:00
-- url     : https://prove2.me/submissions/c71f769f-8351-49dc-8be5-7e795625dc1d

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_ed.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCarries
import Theorems.hex_fd.hex_d3.Thm_Formalism_IndefR_Links_RealDat3_prod_lamN
import Theorems.hex_43.hex_2d.Thm_GlobalTheory_ThmBFromScal_act_on_part
import Theorems.hex_90.hex_bb.Thm_GlobalTheory_ThmBFromScal_exists_carries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftRows
noncomputable section
open GlobalTheory GlobalTheory.ThmBFromScal
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
theorem solution {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type}
    [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) {s : ℕ} :
    A3.fam3.Ok3 s → R.WeakCharacterisation F → R.toRealDat.ExAt → GlobalTheory.LiftRows.Scal R.toRealDat R.SF →
    GlobalTheory.LiftRows.MatchUp R.toRealDat R.SF →
    (∀ p c c', R.Carries p c → R.Carries p c' → R.EEc c = R.EEc c' ∧ ∀ i, R.Wc' i c = R.Wc' i c') → R.PThmB := by
  intro _ hC _ hS hM hU
  classical
  unfold GlobalTheory.LiftRows.Scal at hS
  obtain ⟨lam, κ, hκ, hlpos, hW, hE⟩ := hS

  have hK : Lift.IsKap D.R.m (fun t => R.Th t ∘ₗ LinearMap.adjoint (R.Th t)) R.EEp3 R.lamN κ := by
    intro t p x hx
    rw [LinearMap.comp_apply]
    by_cases h0 : R.EEp3 p = ⊥
    · rw [h0, Submodule.mem_bot] at hx
      subst hx
      simp
    · exact (act_on_part R F hC hW hE hM hU (exists_carries R h0).choose_spec t).2 x hx
  by_cases hex : ∃ (_ : T) (p : A3.fam3.base3.Ix), R.EEp3 p ≠ ⊥
  · obtain ⟨t, p, hp⟩ := hex
    have hc := (exists_carries R hp).choose_spec
    have hl := (act_on_part R F hC hW hE hM hU hc t).1
    have hk : R.kap = κ := by
      refine hC.scal.kap κ hK ⟨t, p, hp, ?_⟩
      rw [RealDat3.prod_lamN (R := R) t p, Finset.prod_congr rfl fun i _ => hl i]
      exact (Finset.prod_pos fun i _ => hlpos i t _).ne'
    intro t' p' x hx
    exact (hK t' p' x hx).trans (by rw [hk])
  · push_neg at hex
    intro t p x hx
    rw [hex t p, Submodule.mem_bot] at hx
    subst hx
    simp
