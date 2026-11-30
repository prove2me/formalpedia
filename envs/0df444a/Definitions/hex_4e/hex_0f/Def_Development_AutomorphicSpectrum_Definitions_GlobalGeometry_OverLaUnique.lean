-- Prove2me | Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:57:47.889772+00:00
-- url     : https://prove2.me/theorems/4e0faab6-0cd4-5f82-82be-b6057c7cabfa
-- title:
--   Over La Unique
-- statement:
--   Definitions and structural lemmas for Over La Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/OverLaUnique.lean

import Mathlib
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_62.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_WchartLePreimage
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_59.hex_33.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ValNeBot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7c.hex_4f.Thm_Formalism_L2_Pj_vAtV_add
import Theorems.hex_58.hex_88.Thm_Formalism_L2_Pj_vAtV_mul
import Theorems.hex_cb.hex_05.Thm_Formalism_L2_Pj_vAtV_ne_bot
import Theorems.hex_05.hex_59.Thm_Formalism_L2_Pj_vAtV_smul
import Theorems.hex_c0.hex_6e.Thm_Formalism_L2_Pj_vAtV_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
namespace GlobalTheory.CompanionTheory.Ar.Ref
open NumberField IsDedekindDomain IsLocalRing Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
def cjE (E : Type) [Field E] [NumberField E] [IsCMField E] (x : E) : E := IsCMField.complexConj E x
abbrev SymB {E : Type} [Field E] [NumberField E] (cj : E → E) (Y : Type) [AddCommGroup Y] [Module (𝓞 E) Y] :
    Submodule ℝ (Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) :=
  Formalism.MainNotions.ModuliIntegralCharts.SymB cj Y
abbrev phiC {E : Type} [Field E] [NumberField E] (cj : E → E) {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
    (b : SymB cj Y) : ℝ :=
  Formalism.MainNotions.ModuliIntegralCharts.phiC cj b
def IsPhiAt (la : HeightOneSpectrum (𝓞 c.F)) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (t : ℝ) : Prop :=
  ∃ (e : ℕ) (_ : OverLa la T.V io e) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G)
    (ϖ : T.V) (Q : P.D.toPre.X → ℤ) (β : SymB (cjE E) P.D.toPre.X),
    P.TorsionIso ∧ Irreducible ϖ ∧ QForm.IsQ P.D.toPre ϖ Q ∧
    (∀ a b, (β : P.D.toPre.X →ₗ[ℤ] P.D.toPre.X →ₗ[ℤ] ℝ) a b = QForm.bOf P.D.toPre Q a b) ∧
    (∀ a, (β : P.D.toPre.X →ₗ[ℤ] P.D.toPre.X →ₗ[ℤ] ℝ) a a = 2 * (Q a : ℝ)) ∧
    (∀ a, 0 ≤ (β : P.D.toPre.X →ₗ[ℤ] P.D.toPre.X →ₗ[ℤ] ℝ) a a) ∧
    phiC (cjE E) β = e * t
abbrev PtU (la : HeightOneSpectrum (𝓞 c.F)) : Type :=
  PtV Xo c (fun _ _ y => y.IsAlg) ℝ (IsPhiAt Xo c la) la
def pjSys : PtSys c.F (Rul Xo c) where
  Pt := PtU Xo c
  val y f := vAtV y f
  val_zero y := vAtV_zero y
  val_ne_bot y f := vAtV_ne_bot y f
  val_add y f g := vAtV_add y f g
  val_smul y a f ha := vAtV_smul y a f ha
  val_mul y f g := vAtV_mul y f g
def phU (la : HeightOneSpectrum (𝓞 c.F)) (y : (pjSys Xo c).Pt la) : ℝ := imgV (show PtU Xo c la from y)
variable {Xo c} in

def IsBC {T T' : CDVR} {io : c.F →+* T.Fr} (φ : T.Fr →+* T'.Fr) (y : IntFr Xo c T io)
    (z : IntFr Xo c T' (φ.comp io)) : Prop :=
  letI := io.toAlgebra
  letI := (φ.comp io).toAlgebra
  FrMap ({ φ with commutes' := fun _ => rfl } : T.Fr →ₐ[c.F] T'.Fr) y.1 z.1
def IsFinExt {T T' : CDVR} (φV : T.V →+* T'.V) (φ : T.Fr →+* T'.Fr) (r : ℕ) : Prop :=
  Function.Injective φV ∧ IsLocalHom φV ∧ φV.Finite ∧
    φ.comp (algebraMap T.V T.Fr) = (algebraMap T'.V T'.Fr).comp φV ∧
    0 < r ∧ ∀ x, vV T'.V (φ x) = (r : ℤ) * vV T.V x
def UnifAll : Prop :=
  ∀ (la : HeightOneSpectrum (𝓞 c.F)) (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la T.V io e →
    ∀ y : IntFr Xo c T io, y.IsAlg →
      ∃ (T' : CDVR) (φV : T.V →+* T'.V) (φ : T.Fr →+* T'.Fr) (r : ℕ) (z : IntFr Xo c T' (φ.comp io)) (t : ℝ),
        IsFinExt φV φ r ∧ IsBC φ y z ∧ z.IsAlg ∧ IsPhiAt Xo c la T' (φ.comp io) z t
def levA (R : ℕ) {S : Type} [CommRing S] (x0 : Sp S ⟶ Xo.X) (x : Dw.La) : ptO Xo x0 ⟶ Xo.univ.t.G :=
  toUnit _ ≫ Xo.univ.etaA ((l.A / R ^ 2) • x)
def IsThConst (nab : NabV Xo c) (R : ℕ) {n : ℕ} (x : Fin n → Dw.La) (f : Rul Xo c) : Prop :=
  ∀ (p : TRing c.F) (y : FrPt Xo c p.R),
    ∃ F : Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((R : ℤ) ^ 2) (ptO Xo y.x)),
      (∀ b, IsVtOver Xo.univ.t.G Xo.univ.t.PP R (fun t' => t' = levA Xo R y.x (x b)) y.s
        (levA Xo R y.x (x b) ^ R) (F b)) ∧
      f p y = ∏ b, nab y ((R : ℤ) ^ 2) (F b) 0
variable [StarRing (𝓞 E)]
def JetUp (nab : NabV Xo c) (la : HeightOneSpectrum (𝓞 c.F)) (k : ℕ) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (cc : ℝ) : Prop :=
  ∀ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la T.V io e → ∀ (y : IntFr Xo c T io), y.IsAlg →
    ∀ t : ℝ, IsPhiAt Xo c la T io y t →
      ∃ f ∈ thGen Xo c nab a n, nval T.V e (evI y f) ≤ nuLoc y e k a n + ((cc * t : ℝ) : EReal)
def DepthGe (la : HeightOneSpectrum (𝓞 c.F)) (k : ℕ) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (m : ℝ) : Prop :=
  ∀ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la T.V io e → ∀ (y : IntFr Xo c T io), y.IsAlg →
    (m : EReal) ≤ nuLoc y e k a n
def GermLow (nab : NabV Xo c) (la : HeightOneSpectrum (𝓞 c.F)) (k : ℕ) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ m : ℝ, DepthGe Xo c la k a n m → ∀ f ∈ thGen Xo c nab a n,
    ∀ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la T.V io e → ∀ (y : IntFr Xo c T io), y.IsAlg →
      (m : EReal) ≤ nval T.V e (evI y f)
omit [StarRing (𝓞 E)] in

def PageHyp (Dw : Datum H) (l : Level H) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (g : Fin 2 → ℕ) (cc : ℝ) : Prop :=
  (∀ i, (g i).Prime) ∧ g 0 ≠ g 1 ∧ l.M = g 0 * g 1 ∧
  (∀ i, Nat.card ((Ideal.span {(g i : ℤ)}).primesOver (𝓞 E)) = Module.finrank ℚ E) ∧
  (∃ π : Fin 2 → 𝓞 E, (∀ i, π i * H.bar (π i) = (g i : 𝓞 E)) ∧ l.Mb = Ideal.span {H.bar (π 0) * H.bar (π 1)}) ∧
  (∀ τ (i j : ℕ), i ≤ j → j < Dw.mult τ → a (τ, j) ≤ a (τ, i)) ∧
  Module.finrank ℚ E / 2 * (Dw.p * (Dw.p + 1) + Dw.q * (Dw.q + 1)) ≤ n ∧
  ∀ i, 2 * (DF Dw a : ℝ) * Real.sqrt ((Module.finrank ℚ E * min Dw.p Dw.q : ℕ) : ℝ) < g i ∧
    4 * DF Dw a + 4 ≤ g i ∧
    |(NumberField.discr E : ℝ)| ^ ((2 : ℝ) / Module.finrank ℚ E) / (2 * Module.finrank ℚ E) *
      (((Module.finrank ℚ E * min Dw.p Dw.q : ℕ) : ℝ) ^ 4 * n + 2 * ((Module.finrank ℚ E * min Dw.p Dw.q : ℕ) : ℝ) ^ 3) *
      (DF Dw a : ℝ) ^ 2 / g i ≤ cc
def JetsSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) →
    ∀ nab : NabV Xo c, IsNab Xo c nab → ThValTot Xo c nab →
    ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (g : Fin 2 → ℕ) (cc : ℝ), PageHyp Dw l a n g cc →
    ∀ la : HeightOneSpectrum (𝓞 c.F), ((l.M : ℕ) : 𝓞 c.F) ∉ la.asIdeal → JetUp Xo c nab la l.M a n cc
def LevelSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) →
    ∀ nab : NabV Xo c, IsNab Xo c nab → ThValTot Xo c nab →
    ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (g : Fin 2 → ℕ) (cc : ℝ), PageHyp Dw l a n g cc →
    ∀ (i : Fin 2) (la : HeightOneSpectrum (𝓞 c.F)), ((g i : ℕ) : 𝓞 c.F) ∈ la.asIdeal →
      ∃ m : ℤ, (∀ f ∈ thGen Xo c nab a n, ∀ y : PtU Xo c la, (((m : ℝ)) : EReal) ≤ vAtV y f) ∧
        ∀ y : PtU Xo c la, ∃ f ∈ thGen Xo c nab a n,
          vAtV y f ≤ ((m + ramOverZ la * (DF Dw a : ℝ) / ((g i : ℝ) - 1) + cc * phU Xo c la y : ℝ) : EReal)
section Basic
omit [StarRing (𝓞 E)]
theorem phiC_nonneg {E : Type} [Field E] [NumberField E] (cj : E → E) {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
    (b : SymB cj Y) (hb : ∀ a, 0 ≤ (b : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a a) : 0 ≤ phiC cj b := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨l, -, h, rfl⟩
  by_cases h0 : b = 0
  · simp [h0]
  · exact (h b hb h0).le
example (cj : E → E) (b : SymB cj PUnit.{1}) : phiC cj b = 0 := by
  have hb : b = 0 := by
    apply Subtype.ext; ext a b'
    rw [show a = 0 from rfl, map_zero]; simp
  refine le_antisymm (Real.sInf_nonpos ?_) (phiC_nonneg _ _ fun a => by simp [hb])
  rintro _ ⟨l, -, -, rfl⟩
  simp [hb]
example : (2 * (1 : ℝ) * Real.sqrt ((4 : ℕ) : ℝ) < (11 : ℕ) ∧ 4 * 1 + 4 ≤ 11) ∧ ¬ 4 * 1 + 4 ≤ 7 := by
  have : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [this]; norm_num
end Basic
end GlobalTheory.CompanionTheory.Ar.Ref


