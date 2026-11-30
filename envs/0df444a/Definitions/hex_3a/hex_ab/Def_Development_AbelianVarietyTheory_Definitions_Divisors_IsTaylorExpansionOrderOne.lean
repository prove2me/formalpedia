-- Prove2me | Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:58:59.611131+00:00
-- url     : https://prove2.me/theorems/3aab3cb2-bb59-530b-93a7-58644283e9e7
-- title:
--   Is Taylor Expansion Order One
-- statement:
--   Definitions and structural lemmas for Is Taylor Expansion Order One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsTaylorExpansionOrderOne.lean

import Mathlib
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticChartsRealizationCompPointEq
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Theorems.hex_13.hex_96.Thm_GlobalTheory_AnPer_Hol_ev_apply
import Theorems.hex_03.hex_83.Thm_GlobalTheory_AnPer_Hol_fn_der
import Theorems.hex_34.hex_45.Thm_GlobalTheory_AnPer_Hol_fn_der_comap
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TopologicalSpace CategoryTheory AlgebraicGeometry GlobalTheory.CatCoh GlobalTheory.Cris TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
namespace GlobalTheory.AnPer
section Tay
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : Type} [CommRing R] [Algebra ℂ R]
abbrev evT {W : Opens E} (R : Type) [CommRing R] [Algebra ℂ R] (p : E) (hp : p ∈ W) : R ⊗[ℂ] Hol W →ₐ[ℂ] R :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ R) ((Algebra.ofId ℂ R).comp (Hol.ev p hp)) (fun _ _ ↦ Commute.all _ _)
def IsTay {I : Type} [Fintype I] [DecidableEq I] {g : ℕ} (N : ℕ) (t : I → R) {W : Opens (Tot I g)} {W₀ : Opens (Tot Empty g)}
    (ρ : Hol W →+* R ⊗[ℂ] Hol W₀) : Prop :=
  ∀ (h : Hol W) (p : Tot Empty g) (hp : p ∈ W₀), evT R p hp (ρ h) = GlobalTheory.PeriodFamily.taylor N t fun z ↦ h.fn (z, p.2)
end Tay
namespace Charts
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} {K : Charts F}
  {R : Type} [CommRing R]
def shA {l : Λ} {k k' : K.K} (h : K.le l k' k) : Hol (K.W k) →ₐ[ℂ] Hol (K.W k') :=
  Hol.comap (F.shift l) (F.shift_analytic l (K.base k')) (K.maps h)
variable (K) in

structure DObj (η : Hol F.V →+* R) (M : Ideal R) : Type 1 where

  T : K.Obj
  [alg : Algebra R T.C]
  compat : ∀ f, algebraMap (Hol F.V) T.C f = algebraMap R T.C (η f)
  mem : ∀ d ∈ M, algebraMap R T.C d ∈ T.J
attribute [instance] DObj.alg
variable {η : Hol F.V →+* R} {M : Ideal R}
instance : Category (K.DObj η M) where
  Hom S S' := {f : S.T ⟶ S'.T // ∀ d, f.φ (algebraMap R S.T.C d) = algebraMap R S'.T.C d}
  id S := ⟨𝟙 _, fun _ ↦ rfl⟩
  comp f f' := ⟨f.1 ≫ f'.1, fun d ↦ by rw [comp_φ, f.2, f'.2]⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f f' f'' := Subtype.ext (Category.assoc _ _ _)
variable (K η M) in

@[reducible] def OD : K.DObj η M ⥤ CommAlgCat.{0} R where
  obj S := CommAlgCat.of _ S.T.C
  map f := CommAlgCat.ofHom { (f.1.φ : _ →+* _) with commutes' := f.2 }
variable (K η M) in

def perZD (q : Λ →+ R) : Z1 (K.OD η M) :=
  ⟨fun _ S' f ↦ algebraMap R S'.T.C (q f.1.deg), fun S S' S'' f f' ↦ by
    change algebraMap _ S''.T.C (q (f.1.deg + f'.1.deg)) = f'.1.φ (algebraMap _ _ _) + algebraMap _ S''.T.C _
    rw [f'.2, map_add, map_add]⟩
variable (K η M) in

def perClD (q : Λ →+ R) : CatCoh.H1 (K.OD η M) := H1.mk _ (K.perZD η M q)
variable (K η M) in

def forgetD : CoefMap η K.Oc (K.OD η M) where
  G := { obj S := S.T, map f := f.1 }
  α S := RingHom.id S.T.C
  naturality _ _ := rfl
  smul S r b := by
    change r • (b : S.T.C) = η r • (b : S.T.C)
    rw [Algebra.smul_def, Algebra.smul_def, S.compat]
end Charts
section Theta
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} {K : Charts F}
  {R : Type} [CommRing R] {η : Hol F.V →+* R} {M : Ideal R}
  {B : Type} [CommRing B] {X : Scheme.{0}} {s : X ⟶ Sp B} {σ : B →+* Hol F.V}
  {D : Type} [CommRing D] {J : Ideal D}
structure IsOver (η : Hol F.V →+* R) (M : Ideal R) (s : X ⟶ Sp B) (σ : B →+* Hol F.V) (J : Ideal D) (s' : X ⟶ Sp D)
    (π : D →+* B) (ι : D →+* R) : Prop where
  w : s' = s ≫ spMap π
  mem : ∀ d ∈ J, ι d ∈ M
  red : ∀ d, ι d - η (σ (π d)) ∈ M
variable (r : Real K s σ) (κ : DividedPowers J) {s' : X ⟶ Sp D} {π : D →+* B} {ι : D →+* R} (H : IsOver η M s σ J s' π ι)
def Real.objD (S : K.DObj η M) : Thick κ s' where
  B := S.T.C
  alg := ((algebraMap R S.T.C).comp ι).toAlgebra
  J := S.T.J
  δ := S.T.δ
  nil := letI := S.T.ratAlg; isPDNilpotent_of_rat _ S.T.nil
  dp := letI := S.T.ratAlg; isDPMorphism_of_rat κ S.T.δ _ fun d hd ↦ S.mem _ (H.mem d hd)
  B₀ := S.T.C ⧸ S.T.J
  π := Ideal.Quotient.mk S.T.J
  surj := Ideal.Quotient.mk_surjective
  ker _ := Ideal.Quotient.eq_zero_iff_mem
  x := spMap ((Ideal.Quotient.mk S.T.J).comp S.T.ρ) ≫ r.x S.T.k
  w := by
    rw [H.w, Category.assoc, ← Category.assoc (r.x _), r.w, ← Cris.spMap_comp, ← Cris.spMap_comp]
    congr 1
    refine RingHom.ext fun d ↦ (Ideal.Quotient.eq.2 ?_).symm
    have := S.mem _ (H.red d)
    rw [map_sub, ← S.compat, ← S.T.ρ_cst] at this
    exact this
def Real.coefD : CoefMap ι (O κ s') (K.OD η M) where
  G :=
    { obj := r.objD κ H
      map {S S'} f :=
        { φ := { (f.1.φ : S.T.C →+* S'.T.C) with commutes' := fun d ↦ f.2 (ι d) }
          φ₀ := Ideal.quotientMap S'.T.J (f.1.φ : S.T.C →+* S'.T.C) f.1.mem
          comm := fun _ ↦ rfl
          dp := letI := S'.T.ratAlg; isDPMorphism_of_rat S.T.δ S'.T.δ (f.1.φ : S.T.C →+* S'.T.C) f.1.mem
          pt := r.analyticChartsRealization_comp_point_eq f.1 } }
  α S := RingHom.id S.T.C
  naturality _ _ := rfl
  smul S d c := (Algebra.smul_def (A := S.T.C) (ι d) c).symm
end Theta
section Inhabitants
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}
def jetAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {W : Opens E} (v p : E) (hp : p ∈ W) :
    Hol W →+* DualNumber ℂ where
  toFun h := TrivSqZeroExt.inl (Hol.ev p hp h) + TrivSqZeroExt.inr (Hol.ev p hp (Hol.der v h))
  map_one' := by simp
  map_mul' x y := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [Derivation.leibniz, mul_comm]
  map_zero' := by simp
  map_add' x y := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp
def Charts.dualD (K : Charts F) (k : K.K) (v : I → ℂ) (p : Tot I g) (hp : p ∈ K.W k) :
    K.DObj (jetAt v p.1 (K.base k p hp)) (Ideal.span {DualNumber.eps}) where
  T :=
    { k := k
      C := DualNumber ℂ
      alg := (jetAt v p.1 (K.base k p hp)).toAlgebra
      J := Ideal.span {DualNumber.eps}
      nil := ⟨2, by rw [Ideal.span_singleton_pow, sq, DualNumber.eps_mul_eps]; simp⟩
      ρ := jetAt ((v, 0) : Tot I g) p hp
      ρ_cst := fun f ↦ by
        have e1 : Hol.ev p hp (K.cst k f) = Hol.ev p.1 (K.base k p hp) f := by
          rw [Hol.ev_apply, Hol.ev_apply, K.fn_cst k f hp]
        have e2 : Hol.ev p hp (Hol.der ((v, 0) : Tot I g) (K.cst k f)) =
            Hol.ev p.1 (K.base k p hp) (Hol.der v f) := by
          rw [Hol.ev_apply, Hol.ev_apply, Hol.fn_der _ _ (K.base k p hp)]
          refine (Hol.fn_der_comap _ _ _ _ f hp).trans ?_
          rw [fderiv_fst]; rfl
        change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : DualNumber ℂ) = TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _
        rw [e1, e2] }
  alg := Algebra.id (DualNumber ℂ)
  compat _ := rfl
  mem _ h := h
theorem Charts.dualD_J_ne_bot (K : Charts F) (k : K.K) (v : I → ℂ) (p : Tot I g) (hp : p ∈ K.W k) :
    (K.dualD k v p hp).T.J ≠ ⊥ := by
  intro h
  have h' : (DualNumber.eps : DualNumber ℂ) = 0 := Ideal.span_singleton_eq_bot.1 h
  simpa using congrArg TrivSqZeroExt.snd h'
def Charts.Obj.toD {K : Charts F} (T : K.Obj) : K.DObj (RingHom.id _) ⊥ where
  T := T
  alg := T.alg
  compat _ := rfl
  mem d h := by rw [Ideal.mem_bot.1 h, map_zero]; exact T.J.zero_mem
example : ∃ (S S' : ellFam.allCharts.DObj (RingHom.id _) ⊥) (f : S ⟶ S'), S'.T.J ≠ ⊥ ∧ f.1.deg = (0, 1) :=
  ⟨Charts.Obj.toD _, Charts.Obj.toD _, ⟨ellFam.transl (0, 1) ≫
      ellFam.allCharts.tangentHom ellFam.totChart 0 (fun _ ↦ Complex.I, 0) ellFam_nontrivial.1,
        fun d ↦ AlgHom.commutes _ d⟩,
    Charts.dualAt_J_ne_bot _ _ _ _, add_zero _⟩
example : ∃ (η : Hol ellFam.V →+* DualNumber ℂ) (S : ellFam.allCharts.DObj η (Ideal.span {DualNumber.eps})),
    S.T.J ≠ ⊥ :=
  ⟨_, ellFam.allCharts.dualD ellFam.totChart (fun _ ↦ 1) (fun _ ↦ Complex.I, 0) ellFam_nontrivial.1,
    Charts.dualD_J_ne_bot _ _ _ _ _⟩
def resFib {W : Opens (Tot I g)} {W₀ : Opens (Tot Empty g)} (hW : ∀ p ∈ W₀, ((0 : I → ℂ), p.2) ∈ W) :
    Hol W →ₐ[ℂ] Hol W₀ :=
  Hol.comap (fun p ↦ (0, p.2)) (fun _ _ ↦ analyticAt_const.prod analyticAt_snd) hW
def tay1 {W : Opens (Tot I g)} {W₀ : Opens (Tot Empty g)} (hW : ∀ p ∈ W₀, ((0 : I → ℂ), p.2) ∈ W) (v : I → ℂ) :
    Hol W →+* DualNumber ℂ ⊗[ℂ] Hol W₀ where
  toFun h := 1 ⊗ₜ resFib hW h + DualNumber.eps ⊗ₜ resFib hW (Hol.der (v, 0) h)
  map_one' := by simp [Algebra.TensorProduct.one_def]
  map_mul' x y := by
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, tmul_add, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, DualNumber.eps_mul_eps, zero_tmul, add_zero]
    rw [mul_comm (resFib hW y)]; abel
  map_zero' := by simp
  map_add' x y := by simp only [map_add, tmul_add]; abel
end Inhabitants
end GlobalTheory.AnPer


