-- Prove2me | Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:05:36.939739+00:00
-- url     : https://prove2.me/theorems/c666851f-be97-59a0-9824-15bfffdae210
-- title:
--   Lat PAdd Right
-- statement:
--   Definitions and structural lemmas for Lat PAdd Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LatPAddRight.lean

import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAddRight
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_6a.hex_70.Thm_Formalism_L2_Pj_betaAt_symm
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
namespace Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open Formalism.MainNotions.DIV.Cons (SCF intO)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
structure LatB (E : Type) [Field E] [NumberField E] where
  Y : Type
  [add : AddCommGroup Y]
  [free : Module.Free ℤ Y]
  [fin : Module.Finite ℤ Y]
  [md : Module (𝓞 E) Y]
  beta : Y → Y → ℝ
attribute [instance] LatB.add LatB.free LatB.fin LatB.md
section
variable {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O]
  {β : O →+* c.F} {Y : Model Xo c β} {p : ℕ} {C : SCF p} {P : PointsOfFlagModel.PtC Y C}
def DatAt.toLatB (A : DatAt Y P) : LatB E := ⟨A.Ylat, A.beta⟩
end
open PointsOfFlagModel
variable {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {p : ℕ}
def N3Tower (T : Tower p Xo c) : Prop := (∀ v, N3AtPoints (T.Y v) p) ∧ ∀ n w, N3AtPoints (T.YN n w) p
def UniqTow (T : Tower p Xo c) : Prop := (∀ v, UniqBeta (T.Y v) p) ∧ ∀ n w, UniqBeta (T.YN n w) p
def AddTow (T : Tower p Xo c) : Prop := (∀ v, BetaAdd (T.Y v) p) ∧ ∀ n w, BetaAdd (T.YN n w) p
def BalTow (T : Tower p Xo c) (cj : E → E) : Prop := (∀ v, BetaBal (T.Y v) p cj) ∧ ∀ n w, BetaBal (T.YN n w) p cj
def PosDefTow (T : Tower p Xo c) : Prop := (∀ v, BetaPosDef (T.Y v) p) ∧ ∀ n w, BetaPosDef (T.YN n w) p
def RankTow (T : Tower p Xo c) (r j : ℕ) : Prop := (∀ v, YlRank (T.Y v) p r j) ∧ ∀ n w, YlRank (T.YN n w) p r j
variable {T : Tower p Xo c}
def lattice₂ (hN : N3Tower T) : ∀ {Z : MdlC}, Pt T Z → LatB E
  | .xm, y => (Classical.choice (hN.1 y.1 y.2.1 y.2.2)).toLatB
  | .yy, y => (Classical.choice (hN.1 y.1 y.2.1 y.2.2.1)).toLatB
  | .xn n, y => (Classical.choice (hN.2 n y.1 y.2.1 y.2.2)).toLatB
abbrev YlatP (hN : N3Tower T) {Z : MdlC} (y : Pt T Z) : Type := (lattice₂ hN y).Y
theorem latticeAt_cases (hN : N3Tower T) (Q : LatB E → Prop)
    (hb : ∀ v (C : SCF p) (P : PtC (T.Y v) C) (A : DatAt (T.Y v) P), Q A.toLatB)
    (hd : ∀ n w (C : SCF p) (P : PtC (T.YN n w) C) (A : DatAt (T.YN n w) P), Q A.toLatB) :
    ∀ {Z : MdlC} (y : Pt T Z), Q (lattice₂ hN y)
  | .xm, y => hb y.1 y.2.1 y.2.2 _
  | .yy, y => hb y.1 y.2.1 y.2.2.1 _
  | .xn n, y => hd n y.1 y.2.1 y.2.2 _
theorem latticeAt_form_add_left (hN : N3Tower T) (hA : AddTow T) {Z : MdlC} (y : Pt T Z) (a a' b : YlatP hN y) :
    (lattice₂ hN y).beta (a + a') b = (lattice₂ hN y).beta a b + (lattice₂ hN y).beta a' b :=
  latticeAt_cases hN (fun L => ∀ a a' b : L.Y, L.beta (a + a') b = L.beta a b + L.beta a' b)
    (fun v C P A => hA.1 v C P A) (fun n w C P A => hA.2 n w C P A) y a a' b
theorem latticeAt_form_symm (hN : N3Tower T) {Z : MdlC} (y : Pt T Z) (a b : YlatP hN y) :
    (lattice₂ hN y).beta a b = (lattice₂ hN y).beta b a :=
  latticeAt_cases hN (fun L => ∀ a b : L.Y, L.beta a b = L.beta b a)
    (fun _ _ _ A a b => betaAt_symm _ _ _ a b) (fun _ _ _ _ A a b => betaAt_symm _ _ _ a b) y a b
theorem latticeAt_form_add_right (hN : N3Tower T) (hA : AddTow T) {Z : MdlC} (y : Pt T Z) (a b b' : YlatP hN y) :
    (lattice₂ hN y).beta a (b + b') = (lattice₂ hN y).beta a b + (lattice₂ hN y).beta a b' := by
  rw [latticeAt_form_symm, latticeAt_form_add_left hN hA, latticeAt_form_symm hN y b a, latticeAt_form_symm hN y b' a]
def beP (hN : N3Tower T) (hA : AddTow T) {Z : MdlC} (y : Pt T Z) : YlatP hN y →ₗ[ℤ] YlatP hN y →ₗ[ℤ] ℝ :=
  (AddMonoidHom.mk' (fun a => (AddMonoidHom.mk' (fun b => (lattice₂ hN y).beta a b)
      (fun b b' => latticeAt_form_add_right hN hA y a b b')).toIntLinearMap)
    (fun a a' => by
      ext b
      simp [latticeAt_form_add_left hN hA y a a' b])).toIntLinearMap
end Formalism.L2.Pj


