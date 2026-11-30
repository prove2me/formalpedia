-- Prove2me | Definitions.hex_9c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTwistOfLowers
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTwistOfLowers
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:23:45.276613+00:00
-- url     : https://prove2.me/theorems/9cdcfec0-79b2-596d-a09b-fdeb46c552a1
-- title:
--   Exists Twist Of Lowers
-- statement:
--   Definitions and structural lemmas for Exists Twist Of Lowers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsTwistOfLowers.lean

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_12.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NsmulMemSmulTop
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_b3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TateIsoDifferBySimilitude
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_3e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliRepOfBase
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompEqIdOfTwists
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_b8.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjRigidClosed
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_f1.hex_9a.Thm_GlobalTheory_LevelFibre_level_pos
import Theorems.hex_0e.hex_5e.Thm_GlobalTheory_LevelFibre_mem_of_modN
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_b6.hex_b9.Thm_GlobalTheory_Moduli_LevelAction_etaA_congr
import Theorems.hex_24.hex_39.Thm_GlobalTheory_Moduli_LevelAction_eta_congr
import Theorems.hex_77.hex_78.Thm_GlobalTheory_Moduli_LevelAction_exists_comp_sabMap
import Theorems.hex_81.hex_f3.Thm_GlobalTheory_Moduli_LevelAction_lowerBase_rho
import Theorems.hex_47.hex_a1.Thm_GlobalTheory_Moduli_LevelAction_lowerBase_zeta
import Theorems.hex_d2.hex_bd.Thm_GlobalTheory_Moduli_LevelAction_mem_of_modN
import Theorems.hex_6f.hex_ae.Thm_GlobalTheory_ObjMaps_id_comp_cancel
import Theorems.hex_7c.hex_86.Thm_GlobalTheory_SimAlg_exists_inv
import Theorems.hex_07.hex_c1.Thm_GlobalTheory_SimAlg_sim_group
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field
import Theorems.hex_e2.hex_f2.Thm_GlobalTheory_moduli_rep_of_base
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_fb.hex_e7.Thm_P2M_GlobalTheory_LevelFibre_spMap_id__1667273981db
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
section Field
theorem spMap_comp' {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spMap g ≫ spMap f = spMap (g.comp f) := by
  simp only [spMap, CommRingCat.ofHom_comp, Spec.map_comp]
theorem mem_of_gens {l : Level H} (T : Subfield (KA l)) (h₁ : (baseKA l).ρ ∈ T) (h₂ : (baseKA l).ζ ∈ T) (x : KA l) :
    x ∈ T := by
  obtain ⟨x, hx⟩ := x
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact h₁
    · exact h₂
  | algebraMap q =>
    have : (⟨algebraMap ℚ ℂ q, (IntermediateField.adjoin ℚ {H.rt0, zeta l.A}).algebraMap_mem q⟩ : KA l) = (q : KA l) :=
      Subtype.ext (by simp)
    rw [this]
    exact SubfieldClass.ratCast_mem T q
  | add x y hx hy a b => exact T.add_mem a b
  | inv x hx a => exact T.inv_mem a
  | mul x y hx hy a b => exact T.mul_mem a b
theorem exists_factor {l : Level H} {K : Type} [Field K] (β β' : KA l →+* K) (h₁ : β (baseKA l).ρ = β' (baseKA l).ρ)
    {n : ℤ} (h₂ : β (baseKA l).ζ ^ n = β' (baseKA l).ζ) : ∃ σ : KA l →+* KA l, β.comp σ = β' := by
  have h : ∀ x, ∃ y, β y = β' x := fun x =>
    mem_of_gens (β.fieldRange.comap β') ⟨_, h₁⟩ ⟨(baseKA l).ζ ^ n, (map_zpow₀ _ _ _).trans h₂⟩ x
  choose σ hσ using h
  refine ⟨{ toFun := σ
            map_one' := β.injective (by rw [hσ, map_one, map_one])
            map_mul' := fun a b => β.injective (by rw [hσ, map_mul, map_mul, hσ, hσ])
            map_zero' := β.injective (by rw [hσ, map_zero, map_zero])
            map_add' := fun a b => β.injective (by rw [hσ, map_add, map_add, hσ, hσ]) }, RingHom.ext hσ⟩
theorem zeta_zpow_congr (l : Level H) {i j : ℤ} (h : (l.A : ℤ) ∣ i - j) : (baseKA l).ζ ^ i = (baseKA l).ζ ^ j := by
  have h0 : (baseKA l).ζ ≠ 0 := (baseKA l).ζ_prim.ne_zero l.A_pos.ne'
  rw [← sub_add_cancel i j, zpow_add₀ h0, ((baseKA l).ζ_prim.zpow_eq_one_iff_dvd _).2 h, _root_.one_mul]
end Field
section Obj
variable {l : Level H} {B : Type} [CommRing B] {b : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
def twistObj {s' : S ⟶ Sp (KA l)} (o : Obj D l (baseKA l) s') (g : Sim D) (hpq : 1 ≤ D.p + D.q) (b' : Base l (KA l))
    (hρ : b'.ρ = (baseKA l).ρ) (hζ : b'.ζ = (baseKA l).ζ ^ g.ν l.A) : Obj D l b' s' where
  t := o.t
  proper := o.proper
  ample := o.ample
  ktriv := o.ktriv
  eta a := o.eta (g.f l.M a)
  eta_add a c := by rw [map_add, o.eta_add]
  eta_ker a ha := o.eta_ker _ (LevelTwist.map_mem_smul_top _ _ ha)
  etaA a := o.etaA (g.f l.A a)
  etaA_add a c := by rw [map_add, o.etaA_add]
  etaA_ker a := by rw [map_nsmul, o.etaA_ker]
  geom k _ _ x β hx := by
    obtain ⟨hd, I, hζ', hA', hM⟩ := o.geom k x β hx
    refine ⟨hρ ▸ hd, LevelTwist.twist I g ((SimAlg.sim_group E H D hpq).1 g), ?_, fun a => hA' _,
      fun a ha => hM _ (LevelTwist.map_mem_smul_top _ _ ha)⟩
    rw [LevelTwist.twist_ζ, hζ, map_zpow₀, ← hζ', Units.val_zpow_eq_zpow_val]
end Obj
section Action
variable {l l₂ : Level H} (Xo : Moduli D l₂) (jK : KA l →+* KA l₂)
structure Twist (g : Sim D) (σ : KA l₂ →+* KA l₂) (f : Xo.X ⟶ Xo.X) : Prop where
  fix : σ.comp jK = jK
  root : σ (baseKA l₂).ζ = (baseKA l₂).ζ ^ g.ν l₂.A
  lowM : ∀ a, Xo.univ.eta (g.f l₂.M a) ^ (l₂.M / l.M) = Xo.univ.eta a ^ (l₂.M / l.M)
  lowA : ∀ a, Xo.univ.etaA (g.f l₂.A a) ^ (l₂.A / l.A) = Xo.univ.etaA a ^ (l₂.A / l.A)
  comm : f ≫ Xo.s = Xo.s ≫ spMap σ
  map : ∃ ν : SABMap Xo.univ.t Xo.univ.t f,
    (∀ a, (Xo.univ.eta (g.f l₂.M a)).left ≫ ν.φ = f ≫ (Xo.univ.eta a).left) ∧
    ∀ a, (Xo.univ.etaA (g.f l₂.A a)).left ≫ ν.φ = f ≫ (Xo.univ.etaA a).left
theorem reduced : IsReduced Xo.X := by
  haveI := Xo.smooth
  exact (isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field _ _ Xo.s
    (SmoothOfRelativeDimension.smooth D.dim _)).1
variable {Xo jK}
theorem jK_rho (hj : ∀ x, ((jK x : KA l₂) : ℂ) = ((x : KA l) : ℂ)) : jK (baseKA l).ρ = (baseKA l₂).ρ :=
  lowerBase_rho jK hj
theorem rho_of_fix (hj : ∀ x, ((jK x : KA l₂) : ℂ) = ((x : KA l) : ℂ)) {K : Type} [Field K] {β β' : KA l₂ →+* K}
    (h : β.comp jK = β'.comp jK) : β (baseKA l₂).ρ = β' (baseKA l₂).ρ := by
  rw [← jK_rho hj]; exact RingHom.congr_fun h _
def baseVia (σ : KA l₂ →+* KA l₂) : Base l₂ (KA l₂) where
  unit := (baseKA l₂).unit
  ρ := (baseKA l₂).ρ
  ρ_sq := (baseKA l₂).ρ_sq
  ζ := σ (baseKA l₂).ζ
  ζ_prim := (baseKA l₂).ζ_prim.map_of_injective σ.injective
theorem existsUnique_twist (hpq : 1 ≤ D.p + D.q) (hj : ∀ x, ((jK x : KA l₂) : ℂ) = ((x : KA l) : ℂ))
    {g : Sim D} {σ : KA l₂ →+* KA l₂} (fix : σ.comp jK = jK) (root : σ (baseKA l₂).ζ = (baseKA l₂).ζ ^ g.ν l₂.A) :
    ∃! f : Xo.X ⟶ Xo.X, f ≫ Xo.s = Xo.s ≫ spMap σ ∧ ∃ ν : SABMap Xo.univ.t Xo.univ.t f,
      (∀ a, (Xo.univ.eta (g.f l₂.M a)).left ≫ ν.φ = f ≫ (Xo.univ.eta a).left) ∧
      ∀ a, (Xo.univ.etaA (g.f l₂.A a)).left ≫ ν.φ = f ≫ (Xo.univ.etaA a).left := by
  obtain ⟨f, ⟨h₁, ⟨m⟩⟩, hu⟩ := moduli_rep_of_base ObjMaps.id_comp_cancel E H D l₂ Xo _ (baseVia σ) σ _ Xo.s
    (twistObj Xo.univ g hpq (baseVia σ) rfl root) (reduced Xo) (rho_of_fix hj (β' := RingHom.id _) fix) rfl
  exact ⟨f, ⟨h₁, m.toSABMap, m.eta, m.etaA⟩, fun f' ⟨a, ν, b, c⟩ => hu f' ⟨a, ⟨⟨ν, b, c⟩⟩⟩⟩
theorem Twist.unique (hpq : 1 ≤ D.p + D.q) (hj : ∀ x, ((jK x : KA l₂) : ℂ) = ((x : KA l) : ℂ))
    {g g' : Sim D} {σ σ' : KA l₂ →+* KA l₂} {f f' : Xo.X ⟶ Xo.X} (h : Twist Xo jK g σ f) (h' : Twist Xo jK g' σ' f')
    (hσ : σ = σ') (hM : ∀ a, Xo.univ.eta (g.f l₂.M a) = Xo.univ.eta (g'.f l₂.M a))
    (hA : ∀ a, Xo.univ.etaA (g.f l₂.A a) = Xo.univ.etaA (g'.f l₂.A a)) : f = f' := by
  subst hσ
  obtain ⟨ν, a, b⟩ := h'.map
  exact (existsUnique_twist hpq hj h.fix h.root).unique ⟨h.comm, h.map⟩
    ⟨h'.comm, ν, fun x => by rw [hM]; exact a x, fun x => by rw [hA]; exact b x⟩
theorem Twist.one : Twist Xo jK (SimAlg.one D) (RingHom.id _) (𝟙 _) where
  fix := rfl
  root := (zpow_one _).symm
  lowM _ := rfl
  lowA _ := rfl
  comm := by rw [spMap_id', Category.id_comp, Category.comp_id]
  map := ⟨ObjLower.sabId _, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm,
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩
theorem Twist.mul {g g' : Sim D} {σ σ' : KA l₂ →+* KA l₂} {f f' : Xo.X ⟶ Xo.X} (h : Twist Xo jK g σ f)
    (h' : Twist Xo jK g' σ' f') : Twist Xo jK (SimAlg.mul g g') (σ.comp σ') (f ≫ f') where
  fix := by rw [RingHom.comp_assoc, h'.fix, h.fix]
  root := by rw [RingHom.comp_apply, h'.root, map_zpow₀, h.root, ← zpow_mul]; rfl
  lowM a := (h.lowM _).trans (h'.lowM a)
  lowA a := (h.lowA _).trans (h'.lowA a)
  comm := by rw [Category.assoc, h'.comm, ← Category.assoc, h.comm, Category.assoc, spMap_comp']
  map := by
    obtain ⟨ν, a, b⟩ := h.map
    obtain ⟨ν', a', b'⟩ := h'.map
    obtain ⟨n, hn⟩ := exists_comp_sabMap ν ν' rfl
    refine ⟨n, fun x => ?_, fun x => ?_⟩
    · rw [hn, Category.assoc, ← a', ← Category.assoc, ← Category.assoc, ← a]; rfl
    · rw [hn, Category.assoc, ← b', ← Category.assoc, ← Category.assoc, ← b]; rfl
theorem Twist.exists_inv (hpq : 1 ≤ D.p + D.q) (hj : ∀ x, ((jK x : KA l₂) : ℂ) = ((x : KA l) : ℂ))
    {g : Sim D} {σ : KA l₂ →+* KA l₂} {f : Xo.X ⟶ Xo.X} (h : Twist Xo jK g σ f) :
    ∃ g' σ' f', Twist Xo jK g' σ' f' ∧ f ≫ f' = 𝟙 _ := by
  obtain ⟨g', hg'⟩ := (SimAlg.sim_group E H D hpq).2.2.2 g
  have hz : σ (baseKA l₂).ζ ^ g'.ν l₂.A = (baseKA l₂).ζ := by
    rw [h.root, ← zpow_mul, zeta_zpow_congr l₂ (hg' _ l₂.A_pos).2, zpow_one]
  obtain ⟨σ', hσ'⟩ := exists_factor σ (RingHom.id _) (rho_of_fix hj h.fix) hz
  have fix : σ'.comp jK = jK := RingHom.ext fun x => σ.injective
    ((RingHom.congr_fun hσ' (jK x)).trans (RingHom.congr_fun h.fix x).symm)
  have root : σ' (baseKA l₂).ζ = (baseKA l₂).ζ ^ g'.ν l₂.A := σ.injective
    ((RingHom.congr_fun hσ' _).trans (by rw [map_zpow₀, hz]; rfl))
  have eM : ∀ a, Xo.univ.eta (g.f l₂.M (g'.f l₂.M a)) = Xo.univ.eta a := fun a =>
    eta_congr _ (LevelFibre.mem_of_modN l₂ ((hg' _ (level_pos l₂)).1 a).2)
  have eA : ∀ a, Xo.univ.etaA (g.f l₂.A (g'.f l₂.A a)) = Xo.univ.etaA a := fun a =>
    etaA_congr _ ((hg' _ l₂.A_pos).1 a).2
  obtain ⟨f', ⟨a, b⟩, -⟩ := existsUnique_twist (Xo := Xo) hpq hj fix root
  have h' : Twist Xo jK g' σ' f' :=
    ⟨fix, root, fun x => by rw [← h.lowM, eM], fun x => by rw [← h.lowA, eA], a, b⟩
  exact ⟨g', σ', f', h', (h.mul h').unique hpq hj Twist.one hσ' eM eA⟩
def lowUniv (Xo : Moduli D l₂) (hd : l.Dvd l₂) (hj : ∀ x, ((jK x : KA l₂) : ℂ) = ((x : KA l) : ℂ)) :
    Obj D l (lowerBase jK) Xo.s :=
  ObjLower.lower Xo.univ hd rfl (lowerBase_zeta jK hd.2.2 hj)
variable (Xo jK) in

def Grp : Type := {f : Xo.X ⟶ Xo.X // ∃ g σ, Twist Xo jK g σ f}
instance : One (Grp Xo jK) := ⟨⟨𝟙 _, _, _, Twist.one⟩⟩
instance : Mul (Grp Xo jK) := ⟨fun a c => ⟨a.1 ≫ c.1, by
  obtain ⟨g, σ, h⟩ := a.2
  obtain ⟨g', σ', h'⟩ := c.2
  exact ⟨_, _, h.mul h'⟩⟩⟩
theorem Grp.exists_inv (hpq : 1 ≤ D.p + D.q) (hj : ∀ x, ((jK x : KA l₂) : ℂ) = ((x : KA l) : ℂ)) (a : Grp Xo jK) :
    ∃ c : Grp Xo jK, a * c = 1 := by
  obtain ⟨g, σ, h⟩ := a.2
  obtain ⟨g', σ', f', h', e⟩ := h.exists_inv hpq hj
  exact ⟨⟨f', g', σ', h'⟩, Subtype.ext e⟩
@[reducible] def Grp.group (hpq : 1 ≤ D.p + D.q) (hj : ∀ x, ((jK x : KA l₂) : ℂ) = ((x : KA l) : ℂ)) :
    Group (Grp Xo jK) :=
  letI : Inv (Grp Xo jK) := ⟨fun a => (Grp.exists_inv hpq hj a).choose⟩
  Group.ofRightAxioms (fun _ _ _ => Subtype.ext (Category.assoc _ _ _)) (fun _ => Subtype.ext (Category.comp_id _))
    fun a => (Grp.exists_inv hpq hj a).choose_spec
end Action
end GlobalTheory.LevelGroup


