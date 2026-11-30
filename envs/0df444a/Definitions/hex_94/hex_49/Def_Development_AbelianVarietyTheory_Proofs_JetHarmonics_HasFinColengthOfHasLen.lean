-- Prove2me | Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:37:16.940896+00:00
-- url     : https://prove2.me/theorems/9449eef7-10d4-505d-ae5e-657b77c72bf4
-- title:
--   Has Fin Colength Of Has Len
-- statement:
--   Definitions and structural lemmas for Has Fin Colength Of Has Len, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HasFinColengthOfHasLen.lean

import Mathlib
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_90.hex_25.Def_ReciprocityTheory_DualLattices_ProdDvdOfIso
import Definitions.hex_62.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_LieMatrixCoordinates
import Definitions.hex_b4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotIsUnitNatCastOfIsLocalHom
import Definitions.hex_1c.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscriminantGramUnit
import Definitions.hex_b7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpExistsEqAdd
import Definitions.hex_6c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdempotentEmbeddingsCard
import Theorems.hex_40.hex_af.Thm_Formalism_FrobeniusOrbits_Galois_exists_restrict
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.PGsh.Up
open GlobalTheory.IndefiniteRowSideFullHecke.LieMatrixCoordinates GlobalTheory.TorsionCompare NumberField
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AvChartCompare
section Charts
variable {R : Type} [CommRing R]
variable {G : Over (Sp R)} {d : ℕ}
end Charts
section Series
variable {O : Type} [CommRing O] {d : ℕ}
variable {C : Type} [Field C] (v : Valuation C NNReal) [Algebra O C]
def HasFinColength (F : Fin d → PS O 2 d) {s : ℕ} (u : Fin s → Fin d → O) (x : NNReal) : Prop :=
  ∃ S : Set (PS O 1 d), S.Finite ∧ (∀ χ ∈ S, IsMultSeries F χ) ∧
    HasLen v O ((Fin s → O) ⧸
      Submodule.span O {l | ∃ χ ∈ S, l = fun i => linCoeff χ ⬝ᵥ u i}) x
variable {v}
end Series
section Emb
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
theorem exists_extend (τ : 𝓞 E →+* C) : ∃! σ : E →+* C, ∀ a : 𝓞 E, σ a = τ a := by
  have hτ : Function.Injective τ := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra h
    obtain ⟨n, hn⟩ := (Submodule.ne_bot_iff _).1
      (Ideal.IsIntegral.comap_ne_bot ℤ (I := RingHom.ker τ) h)
    have h1 : τ (algebraMap ℤ (𝓞 E) n) = 0 := hn.1
    simp [hn.2] at h1
  refine ⟨IsFractionRing.lift (K := E) hτ, fun a => IsFractionRing.lift_algebraMap hτ a,
    fun σ h => IsFractionRing.ringHom_ext (A := 𝓞 E) fun a => ?_⟩
  rw [IsFractionRing.lift_algebraMap]; exact h a
theorem exists_restrict (hv : v.Integers O) (σ : E →+* C) :
    ∃ τ : 𝓞 E →+* O, ∀ a : 𝓞 E, σ a = algebraMap O C (τ a) := by
  have h : ∀ a : 𝓞 E, ∃ z : O, algebraMap O C z = σ a := fun a => by
    have h1 : IsIntegral ℤ (σ a) := a.isIntegral_coe.map σ.toIntAlgHom
    exact hv.exists_of_le_one (hv.isIntegral_iff_v_le_one.1 h1.tower_top)
  choose f hf using h
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    fun a => (hf a).symm⟩ <;> intros <;> apply hv.hom_inj <;> simp [hf]
def embEquiv (hv : v.Integers O) : (𝓞 E →+* O) ≃ (E →+* C) :=
  Equiv.ofBijective (fun τ => (exists_extend ((algebraMap O C).comp τ)).choose) (by
    constructor
    · intro τ τ' h
      ext a
      apply hv.hom_inj
      have h1 := (exists_extend ((algebraMap O C).comp τ)).choose_spec.1 a
      have h2 := (exists_extend ((algebraMap O C).comp τ')).choose_spec.1 a
      exact h1.symm.trans ((DFunLike.congr_fun h (a : E)).trans h2)
    · intro σ
      obtain ⟨τ, hτ⟩ := exists_restrict hv σ
      exact ⟨τ, ((exists_extend ((algebraMap O C).comp τ)).choose_spec.2 σ hτ).symm⟩)
end Emb
section Places
variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)]
  {C : Type} [Field C] [CharZero C] {v : Valuation C NNReal} {O : Type} [CommRing O]
  [Algebra O C] [Algebra ℤ_[p] O]
def Under (w : AvDefs.Place p (𝓞 E)) (P : Ideal (𝓞 E)) : Prop :=
  IsPrimeUnder (GlobalTheory.CutMultiplicationUnits.placeEquiv w).toPlace P
variable {w : AvDefs.Place p (𝓞 E)} {P : Ideal (𝓞 E)}
end Places
def AvAtCM (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (T : Type) [CommRing T] [IsDomain T] [IsLocalRing T] [IsNoetherianRing T] [CharZero T]
    [IsAdicComplete (IsLocalRing.maximalIdeal T) T], ¬ IsUnit (p : T) →
    ∀ (G : Over (Sp T)) [GrpObj G] [IsCommMonObj G]
      (D : DegData T (IsLocalRing.maximalIdeal T))
      (A : PolAV (Spec (CommRingCat.of (FractionRing T))))
      (U : UnifPre (IsLocalRing.maximalIdeal T) D A G)
      (d : ℕ) (F : FGLaw T d) (x : ∀ m : ℕ, algOver T (JetR T (Fin 1 × Fin d) m) ⟶ G),
      IsChartJ G F x →
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)],
      (∀ a : 𝓞 E, ((star a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) →
    ∀ [Module (𝓞 E) D.toPre.X] (io : RingAct G (𝓞 E))
      (oD : D.OAct (𝓞 E)) (oA : A.OAct (𝓞 E)), U.OLinear (𝓞 E) oD oA io →
    ∀ (act : Germ.OAct (𝓞 E) F), ChartActs G x io act →
    ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal)
      (O : Type) [CommRing O] [Algebra O C], v.Integers O →
      ∀ [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O]
        (iota : T →+* O), IsLocalHom iota →
      ∀ (w : AvDefs.Place p (𝓞 E)) (t : Fin w.n ≃ AvDefs.Emb (O := O) w.e) (vd : ℝ),
        AvDefs.HasVd p v w t vd →
      ∀ (rp rm : ℕ) (W : Fin w.n → Fin rp → Fin d → O),
        (∀ j, IsEigBasis (actMap iota act) ((t j : AvDefs.Emb (O := O) w.e) : 𝓞 E →+* O) (W j)) →
        (∀ τ ∈ AvDefs.Emb (O := O) w.bar,
          ∃ W' : Fin rm → Fin d → O, IsEigBasis (actMap iota act) τ W') →
      ∃ xs : Fin w.n → NNReal, (∀ j, HasAF v (F.mapF iota) (W j) (xs j)) ∧
        v (algebraMap O C (p : O)) ^ ((w.n : ℝ) * rm * (1 / ((p : ℝ) - 1) + vd / 2)) ≤ ∏ j, xs j
abbrev Conclusion : Type 1 :=
  ∀ {T : Type} [CommRing T] {E : Type} [Field E] [NumberField E] {d : ℕ} (_F : FGLaw T d)
    {C : Type} [Field C] [CharZero C] (_v : Valuation C NNReal) {O : Type} [CommRing O]
    [Algebra O C] (_io : T →+* O) (_w : Ideal (𝓞 E)) {rp : ℕ} (_rm : ℕ)
    (_u : (E →+* C) → Fin rp → Fin d → O), Prop
def OverCharts (p : ℕ) [Fact p.Prime] (Q : Conclusion) : Prop :=
  ∀ (T : Type) [CommRing T] [IsDomain T] [IsLocalRing T] [IsNoetherianRing T] [CharZero T]
    [IsAdicComplete (IsLocalRing.maximalIdeal T) T], ¬ IsUnit (p : T) →
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)],
    (∀ a : 𝓞 E, ((star a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) →
  ∀ (D : DegData T (IsLocalRing.maximalIdeal T)) [Module (𝓞 E) D.toPre.X]
    (A : PolAV (Spec (CommRingCat.of (FractionRing T))))
    (G : Over (Sp T)) [GrpObj G] [IsCommMonObj G]
    (U : UnifPre (IsLocalRing.maximalIdeal T) D A G)
    (ιD : D.OAct (𝓞 E)) (ιA : A.OAct (𝓞 E)) (ιG : RingAct G (𝓞 E)),
    U.OLinear (𝓞 E) ιD ιA ιG →
  ∀ (d : ℕ) (x : JetFam G d) (F : FGLaw T d) (α : Germ.OAct (𝓞 E) F),
    IsJetChart G x → IsLawOf G x F → IsActOf G x ιG α →
  ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal)
    (O : Type) [CommRing O] [Algebra O C] [IsAdicComplete (Ideal.span {(p : O)}) O],
    v.Integers O →
  ∀ (io : T →+* O), IsLocalHom io →
  ∀ (w : Ideal (𝓞 E)), w.IsPrime → (p : 𝓞 E) ∈ w → w ≠ w.comap (starRingEnd (𝓞 E)) →
  ∀ (rp rm : ℕ) (u : (E →+* C) → Fin rp → Fin d → O) (u' : (E →+* C) → Fin rm → Fin d → O),
    (∀ τ, Induces v τ w → IsEigenBasis α io τ (u τ)) →
    (∀ σ, Induces v σ (w.comap (starRingEnd (𝓞 E))) → IsEigenBasis α io σ (u' σ)) →
    Q F v io w rm u
def bound_vp (p : ℕ) {E : Type} [Field E] [NumberField E] (w : Ideal (𝓞 E)) (r : ℝ) : ℝ :=
  (localDeg p w : ℝ) * r * (1 / ((p : ℝ) - 1) + vd_vp p w / 2)
def ColengthsExist (p : ℕ) : Conclusion := fun {_} _ {_} _ _ {_} F {_} _ _ v {_} _ _ io w {_} _ u =>
  ∀ τ, Induces v τ w → ∃ a : ℝ, HasColength_vp p v F io (u τ) a
open Classical in

def ColengthsBounded (p : ℕ) : Conclusion :=
  fun {_} _ {E} _ _ {_} F {C} _ _ v {_} _ _ io w {_} rm u =>
  ∀ a : (E →+* C) → ℝ, (∀ τ, Induces v τ w → HasColength_vp p v F io (u τ) (a τ)) →
    ∑ τ ∈ Finset.univ.filter (fun τ : E →+* C => Induces v τ w), a τ ≤ bound_vp p w rm
open Classical in

def FiniteColengthsBounded (p : ℕ) : Conclusion :=
  fun {_} _ {E} _ _ {_} F {C} _ _ v {_} _ _ io w {_} rm u =>
  ∃ xs : (E →+* C) → NNReal, (∀ τ, Induces v τ w → HasFinColength v (F.mapF io) (u τ) (xs τ)) ∧
    v (p : C) ^ bound_vp p w rm ≤
      ∏ τ ∈ Finset.univ.filter (fun τ : E →+* C => Induces v τ w), xs τ
end GlobalTheory.AvChartCompare


