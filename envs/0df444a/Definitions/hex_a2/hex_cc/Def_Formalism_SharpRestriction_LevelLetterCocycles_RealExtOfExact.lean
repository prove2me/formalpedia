-- Prove2me | Definitions.hex_a2.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_RealExtOfExact
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RealExtOfExact
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T09:33:37.025889+00:00
-- url     : https://prove2.me/theorems/a2cc692c-a7dc-4e18-9682-f4060b3acb69
-- title:
--   Real Ext Of Exact
-- statement:
--   Definitions and structural lemmas for Real Ext Of Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RealExtOfExact.lean

import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_33.hex_32.Thm_Formalism_MainNotions_WachCoordinates_Br_Coord_t_letter
import Theorems.hex_a9.hex_ed.Thm_Formalism_MainNotions_WachCoordinates_Br_map_smulA
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_93.hex_cc.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_Coord_t___7391a3013198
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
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
namespace Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
    {I : BaseId W} {T Y : LocLat G Qp LL O}
def UnitBasis (W : LocWach PD LL O v n) (e : W.DD W.one) : Prop :=
  ∀ x : W.DD W.one, ∃! ε : W.EE, x = ε • e
def BKExt (W : LocWach PD LL O v n) (e : W.DD W.one) : Prop :=
  ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ w : ↥(W.wachCocyclesDelta T), W.clK T w ∈ latticeFiniteCohomology PD T.L →
    ∃ (Y : LocLat G Qp LL O) (ι : LatHom T.L Y.L) (π : LatHom Y.L W.one.L),
      IsSESLat (Qp := Qp) ι π ∧ CrysLat PD Y ∧ Function.Injective (W.map ι) ∧
      (∀ x, W.map π x = 0 ↔ ∃ u, W.map ι u = x) ∧
      ∃ E : W.DD Y, (∀ δ ∈ W.DelF, W.γD Y δ E = E) ∧ W.map π E = e ∧
        W.map ι (w : W.DD T × W.DD T).1 = W.φD Y E - E ∧
        W.map ι (w : W.DD T × W.DD T).2 = W.γD Y W.gamK E - E
def coef {e : W.DD W.one} (hB : UnitBasis W e) (x : W.DD W.one) : W.EE := (hB x).choose
theorem coef_spec {e : W.DD W.one} (hB : UnitBasis W e) (x : W.DD W.one) : x = coef hB x • e :=
  (hB x).choose_spec.1
theorem coef_unique {e : W.DD W.one} (hB : UnitBasis W e) {x : W.DD W.one} {ε : W.EE}
    (h : x = ε • e) : ε = coef hB x :=
  (hB x).choose_spec.2 ε h
def sec {e : W.DD W.one} (hB : UnitBasis W e) (E : W.DD Y) : W.DD W.one →ₗ[W.EE] W.DD Y where
  toFun x := coef hB x • E
  map_add' x y := by
    rw [← add_smul]
    congr 1
    exact (coef_unique hB (by rw [add_smul, ← coef_spec, ← coef_spec])).symm
  map_smul' a x := by
    rw [RingHom.id_apply, smul_smul]
    congr 1
    exact (coef_unique hB (by rw [mul_smul, ← coef_spec])).symm
theorem sec_apply {e : W.DD W.one} (hB : UnitBasis W e) (E : W.DD Y) (x : W.DD W.one) :
    sec hB E x = coef hB x • E := rfl
theorem sec_smulA {e : W.DD W.one} (hB : UnitBasis W e) (E : W.DD Y) (a : LetA O n)
    (x : W.DD W.one) : sec hB E (a • x) = a • sec hB E x := by
  rw [← algebraMap_smul W.EE a x, map_smul, algebraMap_smul]
theorem map_sec {e : W.DD W.one} (hB : UnitBasis W e) {E : W.DD Y} (π : LatHom Y.L W.one.L)
    (hE : W.map π E = e) (x : W.DD W.one) : W.map π (sec hB E x) = x := by
  rw [sec_apply, map_smul, hE, ← coef_spec]
theorem γ_sec {e : W.DD W.one} (hB : UnitBasis W e) {E : W.DD Y} (g : W.Gam)
    (he : W.γD W.one g e = e) (hE : W.γD Y g E = E) (x : W.DD W.one) :
    W.γD Y g (sec hB E x) = sec hB E (W.γD W.one g x) := by
  rw [sec_apply, sec_apply, W.γD_smul, hE]
  congr 1
  apply coef_unique
  have h1 := congrArg (W.γD W.one g) (coef_spec hB x)
  rw [W.γD_smul, he] at h1
  exact h1
structure ExtIn (e : W.DD W.one) (ι : LatHom T.L Y.L) (π : LatHom Y.L W.one.L) (E : W.DD Y) :
    Prop where

  inj : Function.Injective (W.map ι)

  exact : ∀ x, W.map π x = 0 ↔ ∃ u, W.map ι u = x

  eΔ : ∀ δ ∈ W.DelF, W.γD W.one δ e = e

  EΔ : ∀ δ ∈ W.DelF, W.γD Y δ E = E

  πE : W.map π E = e

  crysT : IsCrys PD T.ρ
  crysY : IsCrys PD Y.ρ
  crys1 : IsCrys PD W.one.ρ
variable {e : W.DD W.one} {ι : LatHom T.L Y.L} {π : LatHom Y.L W.one.L} {E : W.DD Y}
def toY (hB : UnitBasis W e) (X : ExtIn e ι π E) (C : Coord W I T) (C₀ : Coord W I W.one)
    (i : ZMod n) : C.V × C₀.V →+ ↥(DDl W Y i) where
  toFun p := ⟨W.map ι (C.t i p.1) + sec hB E (C₀.t i p.2), by
    refine ⟨?_, fun δ hδ => ?_⟩
    · rw [smul_add, ← map_smulA, ← sec_smulA, C.t_letter, C₀.t_letter]
    · rw [map_add, ← W.map_γ, γ_sec hB δ (X.eΔ δ hδ) (X.EΔ δ hδ), C.t_Δ i _ δ hδ, C₀.t_Δ i _ δ hδ]⟩
  map_zero' := by
    apply Subtype.ext
    simp [C.t_zero, C₀.t_zero]
  map_add' p q := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add, C.t_add, C₀.t_add, map_add, AddSubgroup.coe_add]
    abel
theorem toY_coe (hB : UnitBasis W e) (X : ExtIn e ι π E) (C : Coord W I T) (C₀ : Coord W I W.one)
    (i : ZMod n) (p : C.V × C₀.V) :
    ((toY hB X C C₀ i p : ↥(DDl W Y i)) : W.DD Y) =
      W.map ι (C.t i p.1) + sec hB E (C₀.t i p.2) := rfl
theorem map_π_ι (X : ExtIn e ι π E) (u : W.DD T) : W.map π (W.map ι u) = 0 :=
  (X.exact _).2 ⟨u, rfl⟩
theorem coord_eq_zero_of_t_eq_zero {T' : LocLat G Qp LL O} (C : Coord W I T') (i : ZMod n) (x : C.V)
    (h : C.t i x = 0) : x = 0 :=
  (AddEquiv.map_eq_zero_iff (C.θ i)).1 (Subtype.ext h)
theorem toY_bij (hB : UnitBasis W e) (X : ExtIn e ι π E) (C : Coord W I T) (C₀ : Coord W I W.one)
    (i : ZMod n) : Function.Bijective (toY hB X C C₀ i) := by
  have hπι : ∀ u, W.map π (W.map ι u) = 0 := map_π_ι X
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hp
    have h0 : W.map ι (C.t i a) + sec hB E (C₀.t i b) = 0 :=
      (toY_coe hB X C C₀ i (a, b)).symm.trans (congrArg Subtype.val hp)
    have hb : C₀.t i b = 0 := by
      have h2 := congrArg (W.map π) h0
      rw [map_add, hπι, map_sec hB π X.πE, zero_add, map_zero] at h2
      exact h2
    have hb0 : b = 0 := coord_eq_zero_of_t_eq_zero C₀ i b hb
    rw [hb, map_zero, add_zero] at h0
    have ha : C.t i a = 0 := X.inj (h0.trans (map_zero _).symm)
    exact Prod.ext (coord_eq_zero_of_t_eq_zero C i a ha) hb0
  · rintro ⟨y, hy⟩
    obtain ⟨hyl, hyΔ⟩ := id hy
    obtain ⟨x, hx⟩ : ∃ x, x = W.map π y := ⟨_, rfl⟩
    have hxl : (letE i : LetA O n) • x = x := by rw [hx, ← map_smulA, hyl]
    have hxΔ : ∀ δ ∈ W.DelF, W.γD W.one δ x = x := fun δ hδ => by
      rw [hx, ← W.map_γ, hyΔ δ hδ]
    obtain ⟨u, hu⟩ := (X.exact (y - sec hB E x)).1 (by
      rw [map_sub, map_sec hB π X.πE, hx, sub_self])
    have hul : (letE i : LetA O n) • u = u := X.inj (by
      rw [map_smulA, hu, smul_sub, hyl, ← sec_smulA, hxl])
    have huΔ : ∀ δ ∈ W.DelF, W.γD T δ u = u := fun δ hδ => X.inj (by
      rw [W.map_γ, hu, map_sub, hyΔ δ hδ, γ_sec hB δ (X.eΔ δ hδ) (X.EΔ δ hδ), hxΔ δ hδ])
    refine ⟨((C.θ i).symm ⟨u, hul, huΔ⟩, (C₀.θ i).symm ⟨x, hxl, hxΔ⟩), ?_⟩
    apply Subtype.ext
    rw [toY_coe]
    simp only [Coord.t, AddEquiv.apply_symm_apply]
    rw [hu, sub_add_cancel]
def coordY (hB : UnitBasis W e) (X : ExtIn e ι π E) (C : Coord W I T) (C₀ : Coord W I W.one) :
    Coord W I Y where
  V := C.V × C₀.V
  θ i := AddEquiv.ofBijective (toY hB X C C₀ i) (toY_bij hB X C C₀ i)
  θ_smul i a p := by
    change W.map ι (C.t i (a • p).1) + sec hB E (C₀.t i (a • p).2) =
      I.d a • (W.map ι (C.t i p.1) + sec hB E (C₀.t i p.2))
    rw [Prod.smul_fst, Prod.smul_snd, C.t_smul, C₀.t_smul, map_smulA, sec_smulA, smul_add]
theorem coordY_t_apply_eq_map_add_sec (hB : UnitBasis W e) (X : ExtIn e ι π E) (C : Coord W I T) (C₀ : Coord W I W.one)
    (i : ZMod n) (a : C.V) (b : C₀.V) :
    (coordY hB X C C₀).t i ((a, b) : C.V × C₀.V) = W.map ι (C.t i a) + sec hB E (C₀.t i b) := rfl
def realExtOf (hB : UnitBasis W e) (X : ExtIn e ι π E) (C : Coord W I T) (C₀ : Coord W I W.one) :
    RealExt C C₀ where
  Y := Y
  ι := ι
  π := π
  CY := coordY hB X C C₀
  hι :=
    { f := LinearMap.inl (PowerSeries O) C.V C₀.V
      coord_hom_map_trace := fun i a => by
        change (coordY hB X C C₀).t i ((a, 0) : C.V × C₀.V) = _
        rw [coordY_t_apply_eq_map_add_sec, C₀.t_zero, map_zero, add_zero]
      crys := X.crysT
      crys' := X.crysY }
  hπ :=
    { f := LinearMap.snd (PowerSeries O) C.V C₀.V
      coord_hom_map_trace := fun i p => by
        change C₀.t i p.2 = W.map π ((coordY hB X C C₀).t i ((p.1, p.2) : C.V × C₀.V))
        rw [coordY_t_apply_eq_map_add_sec, map_add, map_π_ι X, map_sec hB π X.πE, zero_add]
      crys := X.crysY
      crys' := X.crys1 }
theorem realExtOf_exact (hB : UnitBasis W e) (X : ExtIn e ι π E) (C : Coord W I T)
    (C₀ : Coord W I W.one) : (realExtOf hB X C C₀).Exact := by
  show Function.Injective (LinearMap.inl (PowerSeries O) C.V C₀.V) ∧
    ∀ x : C.V × C₀.V, LinearMap.snd (PowerSeries O) C.V C₀.V x = 0 ↔
      ∃ u, LinearMap.inl (PowerSeries O) C.V C₀.V u = x
  refine ⟨LinearMap.inl_injective, fun x => ⟨fun h => ⟨x.1, Prod.ext rfl h.symm⟩, ?_⟩⟩
  rintro ⟨u, rfl⟩
  rfl
section Rep
variable [NeZero n]
def pairY (hB : UnitBasis W e) (X : ExtIn e ι π E) (C : Coord W I T) (C₀ : Coord W I W.one)
    (a : C.V) (b : C₀.V) : (coordY hB X C C₀).V := ((a, b) : C.V × C₀.V)
end Rep
end Formalism.MainNotions.WachCoordinates.Br


