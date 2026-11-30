-- Prove2me | Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FractionalBaseInclusion
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FractionalBaseInclusion
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T14:01:33.965154+00:00
-- url     : https://prove2.me/theorems/fe0761fc-a9a8-574c-aa7b-176c2c3b853f
-- title:
--   Fractional Base Inclusion
-- statement:
--   Definitions and structural lemmas for Fractional Base Inclusion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/FractionalBaseInclusion.lean

import Mathlib
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.FractionalBaseInclusion
open Formalism.BasicNotions
variable {D : D7}
def fracBase (D : D7) (i : D.ntw.Tw) : FractionRing (D.ntw.O0 i) →+* FractionRing (D.ntw.O i) :=
  IsFractionRing.map (j := algebraMap (D.ntw.O0 i) (D.ntw.O i)) (D.ntw.O_inj i)
theorem algebraMap_ext_injective (c : NChoice D) (w : D.what₂.places.Pl) :
    Function.Injective (algebraMap (D.ntw.O (c.twI w)) (c.Oe w)) := by
  rw [IsScalarTower.algebraMap_eq (D.ntw.O (c.twI w)) (D.ntw.Ok (c.twI w) (c.k' w)) (c.Oe w), RingHom.coe_comp]
  exact (c.Oe_inj w).comp (D.ntw.Ok_inj _ _)
def fracExt (c : NChoice D) (w : D.what₂.places.Pl) : FractionRing (D.ntw.O (c.twI w)) →+* FractionRing (c.Oe w) :=
  IsFractionRing.map (j := algebraMap (D.ntw.O (c.twI w)) (c.Oe w)) (algebraMap_ext_injective c w)
def embSide (D : D7) (i : D.ntw.Tw) (b : Bool) : D.LL0 →+* FractionRing (D.ntw.O0 i) :=
  if b then D.ntw.emb0 i else D.ntw.emb0b i
def IsInclusion (D : D7) (K : Type) [Field K] [Algebra K D.what₂.LL] (κ : K →+* D.LL0) : Prop :=
  ∀ x : K, ((κ x : D.LL0) : D.what₂.LL) = algebraMap K D.what₂.LL x
def smallEmb (c : NChoice D) (w : D.what₂.places.Pl) {K : Type} [Field K] (κ : K →+* D.LL0) :
    K →+* FractionRing (D.ntw.O (c.twI w)) :=
  (fracBase D (c.twI w)).comp ((embSide D (c.twI w) (c.sd w)).comp κ)
def CompatAt (c : NChoice D) (w : D.what₂.places.Pl) (K : Type) [Field K] [Algebra K D.what₂.LL]
    (ιK : K →+* FractionRing (D.ntw.O (c.twI w))) : Prop :=
  (c.embW w).comp (algebraMap K D.what₂.LL) = (fracExt c w).comp ιK
def EmbCompat : Prop :=
  ∀ (D : D7) (c : NChoice D), NChTie D c →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra K D.what₂.LL] (κ : K →+* D.LL0), IsInclusion D K κ →
      ∀ (w : D.what₂.places.Pl) (ιK : K →+* FractionRing (D.ntw.O (c.twI w))), ιK = smallEmb c w κ →
        CompatAt c w K ιK
example (D : D7) : IsInclusion D D.LL0 (RingHom.id _) := fun _ => rfl
example (c : NChoice D) (w : D.what₂.places.Pl) (y : D.ntw.O0 (c.twI w)) :
    fracExt c w (fracBase D (c.twI w) (algebraMap _ (FractionRing (D.ntw.O0 (c.twI w))) y)) =
      algebraMap (c.Oe w) (FractionRing (c.Oe w))
        (algebraMap (D.ntw.O (c.twI w)) (c.Oe w) (algebraMap (D.ntw.O0 (c.twI w)) (D.ntw.O (c.twI w)) y)) := by
  simp [fracExt, fracBase, IsFractionRing.map]
end GlobalTheory.IndefiniteRowSideFullHecke.FractionalBaseInclusion
end


