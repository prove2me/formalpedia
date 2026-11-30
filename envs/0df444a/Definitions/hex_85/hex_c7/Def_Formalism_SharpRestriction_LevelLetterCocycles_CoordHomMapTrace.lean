-- Prove2me | Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T03:36:07.706124+00:00
-- url     : https://prove2.me/theorems/85c773df-a8ed-4f6e-a68f-87dd7f0b4dba
-- title:
--   Coord Hom Map Trace
-- statement:
--   Definitions and structural lemmas for Coord Hom Map Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CoordHomMapTrace.lean

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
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
namespace Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
theorem φD_smulA (T : LocLat G Qp LL O) (a : LetA O n) (x : W.DD T) :
    W.φD T (a • x) = W.φA a • W.φD T x := by
  show W.φD T (a • x) = (letφ W.φ₀ a) • W.φD T x
  rw [← algebraMap_smul W.EE a x, W.φD_smul, W.φE_ext, algebraMap_smul]
theorem γD_smulA (T : LocLat G Qp LL O) (g : W.Gam) (a : LetA O n) (x : W.DD T) :
    W.γD T g (a • x) = W.γA g a • W.γD T g x := by
  show W.γD T g (a • x) = (letγ (W.γ₀ g) a) • W.γD T g x
  rw [← algebraMap_smul W.EE a x, W.γD_smul, W.γE_ext, algebraMap_smul]
theorem φA_letE (i : ZMod n) : W.φA (letE (i - 1) : LetA O n) = letE i := by
  unfold Formalism.BasicNotions.LocWach.φA letφ letE
  funext j
  by_cases h : j = i <;> simp [Pi.single_apply, h, sub_left_inj]
theorem γA_letE (g : W.Gam) (i : ZMod n) : W.γA g (letE i : LetA O n) = letE i := by
  unfold Formalism.BasicNotions.LocWach.γA letγ letE
  funext j
  by_cases h : j = i <;> simp [Pi.single_apply, h]
structure BaseId where
  Bs : Formalism.ExponentWindows.E.Base O
  ι : PowerSeries O →ₐ[O] PowerSeries O
  ι_X : ι PowerSeries.X = W.π₀₁
  ι_φ : ∀ a, ι (Bs.φ a) = W.φ₀ (ι a)
  ι_γ : ∀ a, ι (Bs.γ a) = W.γ₀ W.gamK (ι a)
  ι_Δ : ∀ δ ∈ W.DelF, ∀ a, W.γ₀ δ (ι a) = ι a
  ℓ_eq : Bs.ℓ = PD.p
variable {W}
def BaseId.d (I : BaseId W) : PowerSeries O →ₐ[O] LetA O n := AlgHom.pi fun _ => I.ι
@[simp] theorem BaseId.d_apply (I : BaseId W) (a : PowerSeries O) (i : ZMod n) : I.d a i = I.ι a := rfl
theorem BaseId.φA_d (I : BaseId W) (a : PowerSeries O) : W.φA (I.d a) = I.d (I.Bs.φ a) := by
  funext i
  show W.φ₀ (I.d a (i - 1)) = I.d (I.Bs.φ a) i
  rw [BaseId.d_apply, BaseId.d_apply, I.ι_φ]
theorem BaseId.γA_d (I : BaseId W) (a : PowerSeries O) : W.γA W.gamK (I.d a) = I.d (I.Bs.γ a) := by
  funext i
  show W.γ₀ W.gamK (I.d a i) = I.d (I.Bs.γ a) i
  rw [BaseId.d_apply, BaseId.d_apply, I.ι_γ]
variable (W)
def DDl (T : LocLat G Qp LL O) (i : ZMod n) : AddSubgroup (W.DD T) where
  carrier := {x | (letE i : LetA O n) • x = x ∧ ∀ δ ∈ W.DelF, W.γD T δ x = x}
  zero_mem' := ⟨smul_zero _, fun δ _ => map_zero _⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by rw [smul_add, ha, hb], fun δ hδ => by rw [map_add, ha' δ hδ, hb' δ hδ]⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨by rw [smul_neg, ha], fun δ hδ => by rw [map_neg, ha' δ hδ]⟩
def φl (T : LocLat G Qp LL O) (i : ZMod n) : ↥(DDl W T (i - 1)) →+ ↥(DDl W T i) where
  toFun x := ⟨W.φD T x, by
    refine ⟨?_, fun δ hδ => ?_⟩
    · rw [← φA_letE W i, ← φD_smulA, x.2.1]
    · rw [← W.φγ_comm, x.2.2 δ hδ]⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
def γl (T : LocLat G Qp LL O) (g : W.Gam) (i : ZMod n) : ↥(DDl W T i) →+ ↥(DDl W T i) where
  toFun x := ⟨W.γD T g x, by
    refine ⟨?_, fun δ hδ => ?_⟩
    · conv_lhs => rw [← γA_letE W g i, ← γD_smulA, x.2.1]
    · rw [← W.γD_mul, mul_comm, W.γD_mul, x.2.2 δ hδ]⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
structure Coord (I : BaseId W) (T : LocLat G Qp LL O) where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module (PowerSeries O) V]
  θ : ∀ i : ZMod n, V ≃+ ↥(DDl W T i)
  θ_smul : ∀ (i : ZMod n) (a : PowerSeries O) (x : V),
    ((θ i (a • x) : ↥(DDl W T i)) : W.DD T) = I.d a • ((θ i x : ↥(DDl W T i)) : W.DD T)
attribute [instance] Coord.acg Coord.mod
variable {W}
variable {I : BaseId W} {T : LocLat G Qp LL O}
def Coord.t (C : Coord W I T) (i : ZMod n) (x : C.V) : W.DD T := ((C.θ i x : ↥(DDl W T i)) : W.DD T)
theorem Coord.t_add (C : Coord W I T) (i : ZMod n) (x y : C.V) : C.t i (x + y) = C.t i x + C.t i y := by
  simp only [Coord.t, map_add, AddSubgroup.coe_add]
theorem Coord.t_zero (C : Coord W I T) (i : ZMod n) : C.t i 0 = 0 := by
  simp only [Coord.t, map_zero, ZeroMemClass.coe_zero]
theorem Coord.t_smul (C : Coord W I T) (i : ZMod n) (a : PowerSeries O) (x : C.V) :
    C.t i (a • x) = I.d a • C.t i x := C.θ_smul i a x
theorem Coord.t_inj (C : Coord W I T) (i : ZMod n) {x y : C.V} (h : C.t i x = C.t i y) : x = y :=
  (C.θ i).injective (Subtype.ext h)
def latOf (C : Coord W I T) : Formalism.ExponentWindows.E.Lat I.Bs n C.V where
  φ i := ((C.θ i).symm.toAddMonoidHom.comp (φl W T i)).comp (C.θ (i - 1)).toAddMonoidHom
  γ i := ((C.θ i).symm.toAddMonoidHom.comp (γl W T W.gamK i)).comp (C.θ i).toAddMonoidHom
  φ_semi i a x := by
    apply C.t_inj i
    rw [C.t_smul]
    simp only [Coord.t, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
    change W.φD T (C.t (i - 1) (a • x)) = I.d (I.Bs.φ a) • W.φD T (C.t (i - 1) x)
    rw [C.t_smul, φD_smulA, I.φA_d]
  γ_semi i a x := by
    apply C.t_inj i
    rw [C.t_smul]
    simp only [Coord.t, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
    change W.γD T W.gamK (C.t i (a • x)) = I.d (I.Bs.γ a) • W.γD T W.gamK (C.t i x)
    rw [C.t_smul, γD_smulA, I.γA_d]
  comm i x := by
    apply C.t_inj i
    simp only [Coord.t, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
    change W.φD T (W.γD T W.gamK (C.t (i - 1) x)) = W.γD T W.gamK (W.φD T (C.t (i - 1) x))
    rw [W.φγ_comm]
  N i :=
    { carrier := {x | C.t i x ∈ W.N T}
      zero_mem' := by simp [C.t_zero]
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, C.t_add] at *
        exact (W.N T).add_mem ha hb
      smul_mem' := by
        intro a x hx
        simp only [Set.mem_setOf_eq, C.t_smul] at *
        exact (W.N T).smul_mem _ hx }
theorem t_φ (C : Coord W I T) (i : ZMod n) (x : C.V) :
    C.t i ((latOf C).φ i x) = W.φD T (C.t (i - 1) x) := by
  simp only [Coord.t, latOf, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  rfl
theorem t_γ (C : Coord W I T) (i : ZMod n) (x : C.V) :
    C.t i ((latOf C).γ i x) = W.γD T W.gamK (C.t i x) := by
  simp only [Coord.t, latOf, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  rfl
theorem mem_N (C : Coord W I T) (i : ZMod n) (x : C.V) : x ∈ (latOf C).N i ↔ C.t i x ∈ W.N T := Iff.rfl
variable [NeZero n]
def tot (C : Coord W I T) (y : ZMod n → C.V) : W.DD T := ∑ i, C.t i (y i)
theorem tot_add (C : Coord W I T) (y z : ZMod n → C.V) : tot C (y + z) = tot C y + tot C z := by
  simp only [tot, Pi.add_apply, Coord.t_add, Finset.sum_add_distrib]
theorem tot_zero (C : Coord W I T) : tot C 0 = 0 := by
  simp only [tot, Pi.zero_apply, Coord.t_zero, Finset.sum_const_zero]
def totP (C : Coord W I T) : ((ZMod n → C.V) × (ZMod n → C.V)) →+ W.DD T × W.DD T where
  toFun κ := (tot C κ.1, tot C κ.2)
  map_zero' := by simp [tot_zero]
  map_add' a b := by simp [tot_add]
def ZfD (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) : Submodule O (W.DD T × W.DD T) :=
  ((latticeFiniteCohomology PD T.L).comap (W.clK T)).map (W.wachCocyclesDelta T).subtype
def Zf (C : Coord W I T) : AddSubgroup ((ZMod n → C.V) × (ZMod n → C.V)) :=
  (ZfD W T).toAddSubgroup.comap (totP C)
structure CoordHom {T T' : LocLat G Qp LL O} (C : Coord W I T) (C' : Coord W I T')
    (F : LatHom T.L T'.L) where
  f : C.V →ₗ[PowerSeries O] C'.V
  coord_hom_map_trace : ∀ (i : ZMod n) (x : C.V), C'.t i (f x) = W.map F (C.t i x)
  crys : IsCrys PD T.ρ
  crys' : IsCrys PD T'.ρ
def latHomOf {T T' : LocLat G Qp LL O} {C : Coord W I T} {C' : Coord W I T'} {F : LatHom T.L T'.L}
    (h : CoordHom C C' F) : Formalism.ExponentWindows.E.LatHom (latOf C) (latOf C') where
  f := h.f
  φ_comm i x := by
    apply C'.t_inj i
    rw [h.coord_hom_map_trace, t_φ, t_φ, h.coord_hom_map_trace, W.map_φ]
  γ_comm i x := by
    apply C'.t_inj i
    rw [h.coord_hom_map_trace, t_γ, t_γ, h.coord_hom_map_trace, W.map_γ]
  map_N i x hx := by
    rw [mem_N, h.coord_hom_map_trace]
    exact W.map_N F h.crys h.crys' _ hx
def BaseId.Inj (I : BaseId W) : Prop := Function.Injective I.ι
def BaseId.Full (I : BaseId W) : Prop :=
  ∀ a : PowerSeries O, (∀ δ ∈ W.DelF, W.γ₀ δ a = a) → ∃ f : PowerSeries O, I.ι f = a
structure RealExt (C : Coord W I T) (C₀ : Coord W I W.one) where
  Y : LocLat G Qp LL O
  ι : LatHom T.L Y.L
  π : LatHom Y.L W.one.L
  CY : Coord W I Y
  hι : CoordHom C CY ι
  hπ : CoordHom CY C₀ π
def RealExt.Exact {C : Coord W I T} {C₀ : Coord W I W.one} (R : RealExt C C₀) : Prop :=
  Function.Injective R.hι.f ∧ ∀ x, R.hπ.f x = 0 ↔ ∃ u, R.hι.f u = x
def RealExt.ext {C : Coord W I T} {C₀ : Coord W I W.one} (R : RealExt C C₀) (h : R.Exact) :
    Formalism.ExponentWindows.E.Ext (latOf C) (latOf C₀) where
  VY := R.CY.V
  LY := latOf R.CY
  ι := latHomOf R.hι
  π := latHomOf R.hπ
  ι_inj := h.1
  exact := h.2
end Formalism.MainNotions.WachCoordinates.Br


