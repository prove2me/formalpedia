-- Prove2me | Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T21:39:04.273196+00:00
-- url     : https://prove2.me/theorems/027d96e7-dfc0-50c6-ae89-7488d42f310d
-- title:
--   Br Data
-- statement:
--   Definitions and structural lemmas for Br Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open MvPolynomial Finset
namespace Formalism.MainNotions.PlaneGram
namespace Br
section Rename₂
variable {K : Type} [Field K] {σ τ : Type} (f : σ → τ) (hf : Function.Injective f)
end Rename₂
section Ren2
variable {K : Type} [Field K] {L L' : Type} {r : ℕ}
end Ren2
section Data
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
abbrev zE (J : ℕ) [NeZero J] : Fin J ≃+* ZMod J := ZMod.finEquiv J
variable (Dt : PlaneGramData.SignedChainData p O r J)
def eO : PlaneGramData.TL J Dt.nL r ≃ ((Σ j : ZMod J, Fin (Dt.nL j)) ⊕ (Fin J × Fin r)) where
  toFun x := match x with
    | ⟨j, Sum.inl l⟩ => Sum.inl ⟨j, l⟩
    | ⟨j, Sum.inr m⟩ => Sum.inr ((zE J).symm j, m)
  invFun y := match y with
    | Sum.inl b => ⟨b.1, Sum.inl b.2⟩
    | Sum.inr t => ⟨zE J t.1, Sum.inr t.2⟩
  left_inv := by
    rintro ⟨j, l | m⟩
    · rfl
    · show (⟨zE J ((zE J).symm j), Sum.inr m⟩ : PlaneGramData.TL J Dt.nL r) = ⟨j, Sum.inr m⟩
      rw [RingEquiv.apply_symm_apply]
  right_inv := by rintro (⟨j, l⟩ | ⟨j, m⟩) <;> simp
open Classical in

abbrev toData : TwistData (G.KK O) where
  r := r
  J := J
  Lb := Σ j : ZMod J, Fin (Dt.nL j)
  seg b := (zE J).symm b.1
  sgn b := Dt.sgn b.1 b.2
  dB b := Dt.d ⟨b.1, Sum.inl b.2⟩
  dT t := Dt.d ⟨zE J t.1, Sum.inr t.2⟩
  g t := Dt.gP (zE J t.1) t.2
  nch j := Dt.nch (zE J j)
  chain j i := univ.filter fun b => ∃ l, b = ⟨zE J j, l⟩ ∧ Sum.inl l ∈ Dt.chain (zE J j) i
  th j i := Dt.th (zE J j) i
  sl j i := Dt.sl (zE J j) i
  thl j m := Dt.thL (zE J j) m
  c := ⌈Dt.c⌉₊
  ga α := algebraMap O (G.KK O) (Dt.ga (α.mapDomain (Prod.map (eO Dt).symm id)))
def fM : PlaneGramData.ML J Dt.nL r → (toData Dt).ML
  | PlaneGramData.ML.ll j l => Sum.inl ⟨j, l⟩
  | PlaneGramData.ML.lab j m => Sum.inr (Sum.inl ((zE J).symm j, m))
  | PlaneGramData.ML.wc j m => Sum.inr (Sum.inr (Sum.inl ((zE J).symm j, m)))
  | PlaneGramData.ML.tp j m _ => Sum.inr (Sum.inr (Sum.inr ((zE J).symm j, m)))
def gO : PlaneGramData.TL J Dt.nL r ≃ (toData Dt).OL := eO Dt
def eE : (PlaneGramData.TL J Dt.nL r × Fin r →₀ ℕ) ≃ ((toData Dt).OL × Fin r → ℕ) :=
  (Finsupp.domCongr (Equiv.prodCongr (gO Dt) (Equiv.refl (Fin r)))).toEquiv.trans Finsupp.equivFunOnFinite
instance kkCharZero_data [CharZero O] : CharZero (G.KK O) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective O (G.KK O))
end Data
end Br
end Formalism.MainNotions.PlaneGram


