-- Prove2me | Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:53:05.889853+00:00
-- url     : https://prove2.me/theorems/781e8078-78f0-53dc-8be8-1db8e028e636
-- title:
--   Entry Mem
-- statement:
--   Definitions and structural lemmas for Entry Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/EntryMem.lean

import Definitions.hex_2e.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_DecompSigmaOrd
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_8a.hex_c0.Thm_UpperTheory_V_GradeZeroInterpolatingElement_wt_mem
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV
namespace UpperTheory.V.GradeZeroInterpolatingElement
def tDims (r r' m : ℕ) (j : ℤ × ℤ) : ℕ :=
  if j = wAl ∨ j = wBe ∨ j = wTh then 1 else if j = wPs then r' else if j = -wPs then r else if j = 0 then m else 0
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}
namespace Raw
variable (D : Raw Ω c)
structure ShaCoc (a : c.O) (z : G ℚ Ω → c.O ⧸ Ideal.span {a}) : Prop where
  lc : IsLocallyConstant z
  coc : ∀ g h, z (g * h) = z g + Ideal.Quotient.mk _ ((D.Psi⁻¹ g : c.Oˣ) : c.O) * z h
  unr : D.UnrT z 0
  g0 : z D.g0 = 0
  loc : ∀ v ∈ D.T, ∃ m, ∀ g ∈ D.Gp v, z g = Ideal.Quotient.mk _ ((D.Psi⁻¹ g : c.Oˣ) : c.O) * m - m
end Raw
structure Model (D : Raw Ω c) where
  R : Type
  [cR : CommRing R]
  [aR : Algebra c.O R]
  [coR : IsCO c.O R]
  [dR : IsDomain R]
  W : WPres c.O (ℤ × ℤ) R
  wt_mem : ∀ i, W.wt i ∈ wts
  org : W.HasOrigin
  r : ℕ
  r' : ℕ
  m : ℕ
  one_le : 1 ≤ r
  smooth : SmoothPt W.gr ((W.origin org).comp W.A.val) (tDims r r' m)
  F : Fin (r + 1) → R
  E : Fin r' → R
  Z : Fin m → R
  hF : ∀ i, F i ∈ W.part (-wPs)
  hE : ∀ i, E i ∈ W.part wPs
  hZ : ∀ i, Z i ∈ W.part 0 ∧ W.origin org (Z i) = 0
  S : Type
  [cS : CommRing S]
  [aS : Algebra c.O S]
  [coS : IsCO c.O S]
  π : R →ₐ[c.O] S
  surj : Function.Surjective π
  ker : RingHom.ker π = Ideal.span (Set.range F ∪ Set.range E ∪ Set.range Z)
  ru : Lift c.O D.rbar S
  pt : D.IsPt ru
  gen : ru.Generates
  hom : ∀ g i j, ∃ f ∈ W.part (wt i j), π f = ru.hom g i j
  at0 : ∀ g i j f, π f = ru.hom g i j → W.origin org f = D.r0 g i j
  der : ∀ (a : c.O) (z : G ℚ Ω → c.O ⧸ Ideal.span {a}), a ≠ 0 → D.ShaCoc a z →
    ∃ δ ∈ PtDer (W.origin org) c.O, HasWt W.part (-wPs) δ ∧ (∀ f, π f = 0 → δ f ∈ Ideal.span {a}) ∧
      ∀ g f, (π f = ru.hom g 2 0 → Ideal.Quotient.mk _ (δ f) = Ideal.Quotient.mk _ (D.th g : c.O) * z g) ∧
        (π f = ru.hom g 3 1 → Ideal.Quotient.mk _ (δ f) = Ideal.Quotient.mk _ (D.Psi g : c.O) * z g)
attribute [instance] Model.cR Model.aR Model.coR Model.dR Model.cS Model.aS Model.coS
namespace Model
variable {D : Raw Ω c} (M : Model D)
def sPart (j : ℤ × ℤ) : Submodule c.O M.S := (M.W.part j).map M.π.toLinearMap
instance : SetLike.GradedMonoid M.sPart where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one M.π⟩
  mul_mem := by
    rintro i j _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, SetLike.GradedMul.mul_mem hf hg, map_mul M.π f g⟩
def SS : Subalgebra c.O M.S := gradedSub M.sPart
theorem entry_mem (g : G ℚ Ω) (i j : Fin 4) : M.ru.hom g i j ∈ M.sPart (wt i j) := M.hom g i j
theorem sPart_le {j : ℤ × ℤ} {x : M.S} (hx : x ∈ M.sPart j) : x ∈ M.SS := le_iSup M.sPart j hx
def ent (g : G ℚ Ω) (i j : Fin 4) : M.SS := ⟨M.ru.hom g i j, M.sPart_le (M.entry_mem g i j)⟩
def rS : G ℚ Ω →* M4 M.SS where
  toFun g := Matrix.of (M.ent g)
  map_one' := by
    ext i j
    show M.ru.hom 1 i j = _
    rw [map_one]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' a b := by
    ext i j
    show M.ru.hom (a * b) i j = _
    rw [map_mul]
    simp [Matrix.mul_apply, ent]
def rep {K : Type} [CommRing K] [Algebra c.O K] (ξ : M.SS →ₐ[c.O] K) : G ℚ Ω →* M4 K := mapRep (ξ : M.SS →+* K) M.rS
def aPart (n : ℤ) : Submodule c.O M.R := M.W.part (0, n)
instance : SetLike.GradedMonoid M.aPart where
  one_mem := (SetLike.GradedOne.one_mem : (1 : M.R) ∈ M.W.part 0)
  mul_mem i j a b ha hb := by
    have h : a * b ∈ M.W.part ((0, i) + (0, j)) := SetLike.GradedMul.mul_mem ha hb
    simpa [aPart] using h
def A : Subalgebra c.O M.R := gradedSub M.aPart
def gr (n : ℤ) : Submodule c.O M.A := (M.aPart n).comap M.A.val.toLinearMap
instance : SetLike.GradedMonoid M.gr where
  one_mem := (SetLike.GradedOne.one_mem : (1 : M.R) ∈ M.aPart 0)
  mul_mem _ _ _ _ ha hb := (SetLike.GradedMul.mul_mem ha hb : _ ∈ M.aPart _)
theorem aPart_le {n : ℤ} {x : M.R} (hx : x ∈ M.aPart n) : x ∈ M.A := le_iSup M.aPart n hx
def x0 : M.A →ₐ[c.O] c.O := (M.W.origin M.org).comp M.A.val
def eqns : Eqns M.gr M.x0 M.r 0 M.r' 0 M.m where
  F i := ⟨M.F i, M.aPart_le (n := -1) (M.hF i)⟩
  G := Fin.elim0
  E i := ⟨M.E i, M.aPart_le (n := 1) (M.hE i)⟩
  E' := Fin.elim0
  Z i := ⟨M.Z i, M.aPart_le (n := 0) (M.hZ i).1⟩
  hF i := M.hF i
  hG i := i.elim0
  hE i := M.hE i
  hE' i := i.elim0
  hZ i := M.hZ i
theorem π_mem (f : M.A) : M.π f ∈ M.SS := by
  obtain ⟨f, hf⟩ := f
  refine Submodule.iSup_induction M.aPart (motive := fun f => M.π f ∈ M.SS) hf (fun n a ha => ?_) (by simp)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
  exact M.sPart_le (j := (0, n)) ⟨a, ha, rfl⟩
def toSS : M.A →ₐ[c.O] M.SS := (M.π.comp M.A.val).codRestrict M.SS M.π_mem
end Model
variable (Ω l) in

def SoV : Prop :=
  ∀ ψ : G ℚ Ω →* (PadicAlgCl l)ˣ, IsOpen (ψ.ker : Set (G ℚ Ω)) → ∀ e : ℕ, 1 ≤ e → ∀ θ : G ℚ Ω → PadicAlgCl l,
    (∀ g, θ g * (ψ g : PadicAlgCl l) * algebraMap ℤ_[l] (PadicAlgCl l) (cycZ ℚ Ω l g : ℤ_[l]) ^ e = 1) →
    ∀ z : G ℚ Ω → PadicAlgCl l, Continuous z → (∀ g h, z (g * h) = z g + θ g * z h) →
    (∀ A : ValuationSubring Ω, ∃ m, ∀ g ∈ Ine (F := ℚ) A, z g = θ g * m - m) →
    (∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → ∃ m, ∀ g ∈ Dec (F := ℚ) A, z g = θ g * m - m) →
    ∃ m, ∀ g, z g = θ g * m - m
variable (Ω l) in

def SoFin : Prop :=
  ∀ (c : Coef l) (ψ : G ℚ Ω →* c.Oˣ), IsOpen (ψ.ker : Set (G ℚ Ω)) → ∀ e : ℕ, 1 ≤ e → Chr.V l e ψ ≠ ⊤
structure CohomologyHyp : Prop where
  loc : Loc.LocalPublishedTheorems
  pt : GlobalTheory.Published.PoitouTateNormalised
  gf : GlobalFiniteness
  ge : GlobalEulerChar
  uo : UnramifiedOrthogonality
  gw : GreenbergWiles
end UpperTheory.V.GradeZeroInterpolatingElement
end


