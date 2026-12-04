-- Prove2me | solution 1 for Formalism.L2.SG.NormCut.normExpansionOn_tOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:46:23.268882+00:00
-- url     : https://prove2.me/submissions/da78d1c3-d8a0-4f13-a224-b210db296754

import Mathlib
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_1a.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormCore
import Definitions.hex_8d.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormAsm
import Definitions.hex_e2.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormCut
import Theorems.hex_1c.hex_ab.Thm_Formalism_L2_SG_NormCut_Bl_hsEmb
import Theorems.hex_ed.hex_99.Thm_Formalism_L2_SG_NormCut_inner_Bl
import Theorems.hex_c5.hex_53.Thm_Formalism_L2_SG_NormCut_blockOf_aTerm
import Theorems.hex_61.hex_1b.Thm_Formalism_L2_SG_NormCut_hsEmb_blk
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_4f.hex_2d.Thm_Formalism_L2_SG_NormCut_normExp_abs
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (TR : TypedRed X) (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
variable (F0 F0')
namespace Formalism.L2.SG.NormCut
theorem _root_.solution (hHS : HSBlocks) (hGam : GamProdSum) (hPsi : PsiNatEquiv)
    (S : Set (GTerm X u u' F0 F0' what₂ rows')) (hAbs : (tOf F0 F0' TR cs cs' FdN FdN').AbsConv)
    (hChi : ChiNIndep F0 F0' cs cs') (sc : cs.Cl → Iof TR) (sc' : cs'.Cl → Iof TR)
    (hPh : ColPhase F0 F0' TR cs cs' sc sc') (A : {Λ // Λ ∈ what₂} → Set (Iof TR))
    (A' : {Λ' // Λ' ∈ rows'} → Set (Iof TR)) (hF : ColFree F0 TR cs A sc) (hF' : ColFree F0' TR cs' A' sc')
    (hSat : SatGram F0 F0' TR cs cs' FdN FdN' S A A') :
    (tOf F0 F0' TR cs cs' FdN FdN').NormExpansionOn S := by
  haveI := FiniteDimensional.complete ℂ (X.Vpi u)
  haveI := FiniteDimensional.complete ℂ (X.Vpi u')
  have hpos : ∀ {P Q : Type} (B : Set (Iof TR)) (f : B × P × Q → Iof TR), Function.Bijective f →
      0 < Nat.card B := by
    intro P Q B f hf
    obtain ⟨x, -⟩ := hf.2 1
    exact Nat.card_pos_iff.mpr ⟨⟨x.1⟩, inferInstance⟩
  have hU : ∀ y : Iof TR, y ∈ UG TR → ∀ v, Formalism.L2.SG.GGMirabolic.IsUni D.R.k (y v) := fun y hy => hy
  exact normExp_abs (X := tOf F0 F0' TR cs cs' FdN FdN') (S := S) (lamR := lamQ cs) (lamR' := lamQ cs')
    (Bl := fun ρ ρ' => Bl ρ ρ') (hBl := inner_Bl hHS) (intersection_update_fsHerm_neg_one := positionT) (a := aT cs cs' FdN FdN')
    (ιt := iotaOf TR cs cs') (p := psiG TR) (sR := sc) (sR' := sc')
    (hop := fun t ρ ρ' => by
      show Bl ρ ρ' (Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.TermOp.aTerm cs cs' FdN FdN' t)) = _
      rw [Bl_hsEmb, blockOf_aTerm, hsEmb_blk hChi hPh]
      split_ifs <;> rfl)
    (w := fun q => Real.sqrt (wRow D F0 q.1.1 * wRow D F0' q.2.1))
    (hw0 := fun q => by
      try dsimp only
      rw [(hF q.1).2, (hF' q.2).2]
      apply Real.sqrt_pos.mpr
      apply mul_pos
      · exact inv_pos.mpr (by exact_mod_cast hpos _ _ (hF q.1).1)
      · exact inv_pos.mpr (by exact_mod_cast hpos _ _ (hF' q.2).1))
    (hvec := fun t => by
      show Formalism.L2.SG.TermOp.vec cs cs' FdN FdN' t = _
      simp only [Formalism.L2.SG.TermOp.vec, positionT]
      congr 1
      funext q
      by_cases h : q = (⟨t.lam, t.mem⟩, ⟨t.lam', t.mem'⟩)
      · subst h
        exact Eq.trans (if_pos rfl) (if_pos rfl).symm
      · exact Eq.trans (if_neg h) (if_neg h).symm)
    (hio := fun t => rfl) (U := UG TR)
    (h0 := fun x hx => by
      simp only [UG, Set.mem_setOf_eq, not_forall] at hx
      obtain ⟨v, hv⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [Formalism.L2.SG.GGMirabolic.psiNat, if_neg hv]))
    (hr := fun x y hy => by
      simp only [psiG, Pi.mul_apply, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ => (hPsi _ _ (TR.psi0 v) (x v) (y v) (hU y hy v)).1)
    (hl := fun x y hy => by
      simp only [psiG, Pi.mul_apply, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ => (hPsi _ _ (TR.psi0 v) (x v) (y v) (hU y hy v)).2.1)
    (hn := fun y hy => by
      simp only [psiG, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun v _ => (hPsi _ _ (TR.psi0 v) 1 (y v) (hU y hy v)).2.2)
    (hGG := fun i j => by
      show conj (Formalism.L2.SG.GGMirabolic.gamProd TR.psi0 (j⁻¹ * i)) = _
      congr 1
      obtain ⟨h1, h2⟩ := hGam TR.Pl TR.Fq D.R.k TR.psi0 (j⁻¹ * i)
      have hc : Nat.card (UG TR) = ∏ v, Formalism.L2.SG.GGMirabolic.cardU (TR.Fq v) D.R.k := h2
      rw [h1, gamOf, hc, Nat.cast_prod]
      rfl)
    (A := A) (A' := A') (hA := fun q => (hF q).1) (hA' := fun q => (hF' q).1)
    (hwA := fun q => by
      try dsimp only
      rw [Real.sq_sqrt (by rw [(hF q.1).2, (hF' q.2).2]; positivity), (hF q.1).2, (hF' q.2).2, mul_inv])
    (hsatL := fun q => (hSat q).1) (hsatR := fun q => (hSat q).2) (hsum := hAbs.1) (hsumv := hAbs.2.1)
end Formalism.L2.SG.NormCut
