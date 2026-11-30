-- Prove2me | solution 1 for Formalism.MainNotions.J.sameServed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:55:34.623167+00:00
-- url     : https://prove2.me/submissions/4be39aef-4ce3-4c36-8257-2d735b3d7d27

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
namespace Formalism.MainNotions.J
theorem _root_.solution (K : G.Consts) (A A' : GAll) (hR : A.D.R = A'.D.R)
    (hTT : A.D.host.TT.image Formalism.HC.Frame.A.val = A'.D.host.TT.image Formalism.HC.Frame.A.val)
    (hcls : A.D.host.cls = A'.D.host.cls) (hhP : ∀ p, (A.D.hPf p).val = (A'.D.hPf p).val)
    (hsc : A.L.sc = A'.L.sc) (hSc : A.L.Sc = A'.L.Sc) (heta : A.L.etaSz = A'.L.etaSz)
    (hbs : ∀ (h t : GC.HH A.D) (h' t' : GC.HH A'.D), h.val = h'.val → t.val = t'.val →
      (A.X.bs h t).val = (A'.X.bs h' t').val)
    (hoff : ∀ j (t : GC.HH A.D) (t' : GC.HH A'.D), t.val = t'.val → A.X.off j (false, t) = A'.X.off j (false, t'))
    (hkap : A.X.kapI = A'.X.kapI) (hep : A.X.ep = A'.X.ep)
    (ha : ∀ (t : GC.HH A.D) (t' : GC.HH A'.D), t.val = t'.val → A.a t = A'.a t')
    (hb : ∀ (t : GC.HH A.D) (t' : GC.HH A'.D), t.val = t'.val → A.b t = A'.b t') (p : ℕ) :
    SameServed K A A' p := by
  obtain ⟨⟨R, ⟨TT, T2, u0, cls⟩, hPf⟩, ⟨sc, Sc, η⟩, ⟨bs, h1, h2, off, h3, h4, h5, kapI, ep⟩, a, b⟩ := A
  obtain ⟨⟨R', ⟨TT', T2', u0', cls'⟩, hPf'⟩, ⟨sc', Sc', η'⟩, ⟨bs', h1', h2', off', h3', h4', h5', kapI', ep'⟩, a', b'⟩ := A'
  simp only at hR
  subst hR
  simp only at hTT hcls hhP hsc hSc heta hbs hoff hkap hep ha hb
  have eTT : TT = TT' := Finset.image_injective (Formalism.HC.Frame.A.val_injective _) hTT
  have ehP : hPf = hPf' := funext fun p => Formalism.HC.Frame.A.val_injective _ (hhP p)
  have ebs : bs = bs' := funext fun h => funext fun t => Formalism.HC.Frame.A.val_injective _ (hbs h t h t rfl rfl)
  have ea : a = a' := funext fun t => ha t t rfl
  have eb : b = b' := funext fun t => hb t t rfl
  subst eTT hcls ehP hsc hSc heta ebs hkap hep ea eb
  have hoff' : ∀ j t, off j (false, t) = off' j (false, t) := fun j t => hoff j t t rfl
  let D1 : GC.GD := ⟨R, ⟨TT, T2, u0, cls⟩, hPf⟩
  let D2 : GC.GD := ⟨R, ⟨TT, T2', u0', cls⟩, hPf⟩
  let X1 : GC.Inst D1 ⟨sc, Sc, η⟩ := ⟨bs, h1, h2, off, h3, h4, h5, kapI, ep⟩
  let X2 : GC.Inst D2 ⟨sc, Sc, η⟩ := ⟨bs, h1', h2', off', h3', h4', h5', kapI, ep⟩
  have eVV : GC.VV X1 K a b p = GC.VV X2 K a b p := rfl
  have eSig : GC.Sig X1 K a b p = GC.Sig X2 K a b p := rfl
  have eTau : GC.tauP X1 K a b p = GC.tauP X2 K a b p := rfl
  have eKap : ∀ t0, GC.kapv X1 K a b p t0 = GC.kapv X2 K a b p t0 := fun _ => rfl
  have eSv : cls p = PrimeClass.inertClass → ∀ t0, GC.Sv X1 K a b p t0 = GC.Sv X2 K a b p t0 := by
    intro hc0 t0
    have hp1 : ∀ s e, GC.partner D1 p s e = (false, s + e • hPf p) := by
      intro s e
      show (decide (cls p = PrimeClass.signal ∧ Odd e), s + e • hPf p) = _
      simp [hc0]
    have hp2 : ∀ s e, GC.partner D2 p s e = (false, s + e • hPf p) := by
      intro s e
      show (decide (cls p = PrimeClass.signal ∧ Odd e), s + e • hPf p) = _
      simp [hc0]
    have hfG : ∀ j s, GC.fillG X1 b j (false, s) = GC.fillG X2 b j (false, s) := by
      intro j s
      show (_ + off j (false, s)) - _ = (_ + off' j (false, s)) - _
      rw [hoff']
      rfl
    have hcap : ∀ j s e, GC.capU X1 b p j s e = GC.capU X2 b p j s e := by
      intro j s e
      unfold GC.capU
      rw [hp1, hp2, hfG]
      rfl
    unfold GC.Sv GC.gU GC.g0 GC.Pr
    simp only [hcap, hfG]
    rfl
  have hC0 : (GC.VV X1 K a b p).Nonempty → cls p = PrimeClass.inertClass := by
    intro hne
    by_contra hn
    have : GC.VV X1 K a b p = ∅ := by
      unfold GC.VV
      rw [if_neg]
      rintro ⟨hc, _⟩
      exact hn hc.2.2.1
    rw [this] at hne
    exact Finset.not_nonempty_empty hne
  refine ⟨congrArg (Finset.image Formalism.HC.Frame.A.val) eVV, eSig, eTau, ?_, ?_⟩
  · show GC.ioP X1 K a b p = GC.ioP X2 K a b p
    by_cases hne : (GC.VV X1 K a b p).Nonempty
    · have hne2 : (GC.VV X2 K a b p).Nonempty := hne
      unfold GC.ioP
      rw [dif_pos hne, dif_pos hne2, eSig]
      congr 1
      exact Finset.sup'_congr hne rfl fun t0 _ => eSv (hC0 hne) t0
    · have hne2 : ¬ (GC.VV X2 K a b p).Nonempty := hne
      unfold GC.ioP
      rw [dif_neg hne, dif_neg hne2]
  · show ∀ t0 ∈ GC.VV X1 K a b p, ∀ t0' : GC.HH D2, t0.val = t0'.val →
      GC.kapv X1 K a b p t0 = GC.kapv X2 K a b p t0' ∧ GC.Sv X1 K a b p t0 = GC.Sv X2 K a b p t0'
    intro t0 ht0 t0' htt
    have : t0 = t0' := Formalism.HC.Frame.A.val_injective _ htt
    subst this
    exact ⟨eKap t0, eSv (hC0 ⟨t0, ht0⟩) t0⟩
end Formalism.MainNotions.J
