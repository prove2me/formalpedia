-- Prove2me | Definitions.hex_9c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallinePeriodEqCechDeRhamPeriod
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallinePeriodEqCechDeRhamPeriod
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:06:49.685782+00:00
-- url     : https://prove2.me/theorems/9c31fa9c-a23b-5761-8bbf-a2e69de85954
-- title:
--   Crystalline Period Eq Cech De Rham Period
-- statement:
--   Definitions and structural lemmas for Crystalline Period Eq Cech De Rham Period, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallinePeriodEqCechDeRhamPeriod.lean

import Mathlib
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRulesStatement
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_42.hex_a1.Thm_GlobalTheory_SCV_analyticOnNhd_of_differentiableOn
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_f5.hex_a6.Thm_GlobalTheory_T_uniformisation_preimage_value_rules
import Theorems.hex_b6.hex_80.Thm_P2M_GlobalTheory_valAt__add_b0728a15060b
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_e8.hex_48.Thm_P2M_GlobalTheory_valAt__one_9935cf2928d8
import Theorems.hex_cb.hex_fb.Thm_P2M_GlobalTheory_valAt__zero_f075fc9dd23d
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer GlobalTheory.AnPer GlobalTheory.CatCoh
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PerLink
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
def W (U : A.left.Opens) : Opens (Tot Empty g) := ⟨{p | p.2 ∈ pre u.ex U}, (u.hol U 0).1.preimage continuous_snd⟩
theorem an (U : A.left.Opens) (b : Γ(A.left, U)) :
    AnalyticOnNhd ℂ (fun p : Tot Empty g => val u.ex U b p.2) (W u U) :=
  GlobalTheory.SCV.analyticOnNhd_of_differentiableOn (W u U).isOpen ((u.hol U b).2.comp differentiableOn_snd fun _ h => h)
def valHom (U : A.left.Opens) : Sec (str A) U →ₐ[ℂ] Hol (W u U) where
  toFun b := Hol.mk _ (an u U b)
  map_one' := Subtype.ext (funext fun p => valAt'_one _ p.2)
  map_mul' a b := Subtype.ext (funext fun p => valAt'_mul _ _ a b)
  map_zero' := Subtype.ext (funext fun p => valAt'_zero _ _)
  map_add' a b := Subtype.ext (funext fun p => valAt'_add _ _ a b)
  commutes' c := Subtype.ext (funext fun p => by
    obtain ⟨e, he⟩ := (GlobalTheory.T.uniformisation_preimage_value_rules A g L u).2.2.2.2.2.2.2.2.2.1 U p.1.2 p.2
    exact (he _).trans (e.commutes c))
theorem fn_valHom (U : A.left.Opens) (b : Sec (str A) U) {p : Tot Empty g} (hp : p ∈ W u U) :
    (valHom u U b).fn p = val u.ex U b p.2 := Hol.fn_mk _ (an u U b) hp
@[reducible] def ch : Charts (fibFam u) where
  K := A.left.affineOpens
  W U := W u U.1
  base _ _ _ := trivial
  le _ U' U := U' ≤ U
  le_refl _ := le_rfl
  le_trans h h' := h'.trans h
  maps {l U U'} h p hp := ((GlobalTheory.T.uniformisation_preimage_value_rules A g L u).2.2.1 U.1 l p.2).2 ((GlobalTheory.T.uniformisation_preimage_value_rules A g L u).2.2.2.2.2.1 U.1 U'.1 h hp)
theorem sh_valHom {l : u.Λ} {U V : A.left.affineOpens} (h : (ch u).le l V U) (b : Sec (str A) U.1) :
    Charts.sh h (valHom u U.1 b) = valHom u V.1 (Sec.res (str A) h b) :=
  Hol.ext_fn fun p hp => by
    rw [Charts.fn_sh h _ hp, fn_valHom u _ _ ((ch u).maps h p hp), fn_valHom u _ _ hp,
      (GlobalTheory.T.uniformisation_preimage_value_rules A g L u).2.2.2.2.2.2.2.2.1 U.1 V.1 h b p.2 hp]
    exact (GlobalTheory.T.uniformisation_preimage_value_rules A g L u).2.2.2.1 U.1 b l p.2
def rl : Real (ch u) (str A) (algebraMap ℂ (Hol (fibFam u).V)) where
  x U := spMap (valHom u U.1 : Sec (str A) U.1 →+* Hol (W u U.1)) ≫ affPt (str A) U
  w U := by
    rw [Category.assoc, affPt_w, ← Cris.spMap_comp]
    congr 1
    exact RingHom.ext fun c => (valHom u U.1).commutes c
  compat {l U V} h := by
    rw [← affPt_res (str A) (U := U) (V := V) h, ← Category.assoc, ← Category.assoc, ← Cris.spMap_comp, ← Cris.spMap_comp]
    congr 2
    exact RingHom.ext (sh_valHom u h)
abbrev TU (U : A.left.affineOpens) : Thick (dp0 ℂ) (str A) := Thick.triv (Sec (str A) U.1) (affPt (str A) U) (affPt_w _ U)
def al (U : A.left.affineOpens) : TU U ⟶ (rl u).obj ((ch u).triv U) :=
  Thick.trivHom { (valHom u U.1 : Sec (str A) U.1 →+* Hol (W u U.1)) with commutes' := (valHom u U.1).commutes } (by
    change spMap ((Ideal.Quotient.mk ⊥).comp (valHom u U.1 : Sec (str A) U.1 →+* Hol (W u U.1))) ≫ _ =
      spMap ((Ideal.Quotient.mk ⊥).comp (RingHom.id _)) ≫ spMap _ ≫ _
    rw [← Category.assoc, ← Cris.spMap_comp, RingHom.comp_id])
def evc (f : Z1 (O (dp0 ℂ) (str A))) {T T' : (ch u).Obj} (φ : T ⟶ T') : T'.C := ev f ((rl u).functor.map φ)
def eva (f : Z1 (O (dp0 ℂ) (str A))) (U : A.left.affineOpens) : Hol (W u U.1) := ev f (al u U)
attribute [local instance] opModule isCentralScalar_kaehler isScalarTower_kaehler
def phi {B O : Type} [CommRing B] [Algebra ℂ B] [CommRing O] [Algebra ℂ O] (α : B →ₐ[ℂ] O) (ℓ : Ω[B⁄ℂ] →+ (Fin g → O))
    (h : ∀ (b : B) ω, ℓ (b • ω) = α b • ℓ ω) : TrivSqZeroExt B Ω[B⁄ℂ] →+* TrivSqZeroExt O (Fin g → O) where
  toFun c := TrivSqZeroExt.inl (α c.fst) + TrivSqZeroExt.inr (ℓ c.snd)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by
    refine TrivSqZeroExt.ext (by simp) ?_
    have : (a * b).snd = a.fst • b.snd + b.fst • a.snd := TrivSqZeroExt.snd_mul a b
    rw [TrivSqZeroExt.snd_mul]
    simp [this, h]
theorem fst_phi {B O : Type} [CommRing B] [Algebra ℂ B] [CommRing O] [Algebra ℂ O] (α : B →ₐ[ℂ] O) (ℓ : Ω[B⁄ℂ] →+ (Fin g → O))
    (h : ∀ (b : B) ω, ℓ (b • ω) = α b • ℓ ω) (c : TrivSqZeroExt B Ω[B⁄ℂ]) : (phi α ℓ h c).fst = α c.fst := add_zero _
theorem snd_phi {B O : Type} [CommRing B] [Algebra ℂ B] [CommRing O] [Algebra ℂ O] (α : B →ₐ[ℂ] O) (ℓ : Ω[B⁄ℂ] →+ (Fin g → O))
    (h : ∀ (b : B) ω, ℓ (b • ω) = α b • ℓ ω) (c : TrivSqZeroExt B Ω[B⁄ℂ]) : (phi α ℓ h c).snd = ℓ c.snd := zero_add _
set_option maxHeartbeats 1600000 in

def Phi (U : A.left.affineOpens) (ℓ : Ω[Sec (str A) U.1⁄ℂ] →+ (Fin g → Hol (W u U.1)))
    (h : ∀ b ω, ℓ (b • ω) = valHom u U.1 b • ℓ ω) :
    (diagExt ℂ (Sec (str A) U.1)).thick (affPt (str A) U) (affPt_w _ U) ⟶ (rl u).obj ((ch u).jet U) where
  φ := { phi (valHom u U.1) ℓ h with
    commutes' := fun c => TrivSqZeroExt.ext ((fst_phi _ ℓ h _).trans ((valHom u U.1).commutes c))
      ((snd_phi _ ℓ h _).trans (map_zero ℓ)) }
  φ₀ := (Ideal.Quotient.mk (RingHom.ker (TrivSqZeroExt.fstHom ℂ (Hol (W u U.1)) (Fin g → Hol (W u U.1))).toRingHom)).comp
    ((TrivSqZeroExt.inlHom (Hol (W u U.1)) (Fin g → Hol (W u U.1))).comp (valHom u U.1 : Sec (str A) U.1 →+* Hol (W u U.1)))
  comm c := Ideal.Quotient.eq.2 (by
    change (TrivSqZeroExt.inl (valHom u U.1 c.fst) - phi (valHom u U.1) ℓ h c).fst = 0
    rw [TrivSqZeroExt.fst_sub, fst_phi, TrivSqZeroExt.fst_inl, sub_self])
  dp := by
    letI := ((ch u).jet U).ratAlg
    refine isDPMorphism_of_rat _ ((ch u).jet U).δ (phi (valHom u U.1) ℓ h) fun c hc => ?_
    have h0 : c.fst = 0 := hc
    change (phi (valHom u U.1) ℓ h c).fst = 0
    rw [fst_phi, h0, map_zero]
  pt := by
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ affPt (str A) U) (Cris.spMap_comp (valHom u U.1 : Sec (str A) U.1 →+* Hol (W u U.1))
      ((Ideal.Quotient.mk (RingHom.ker (TrivSqZeroExt.fstHom ℂ (Hol (W u U.1)) (Fin g → Hol (W u U.1))).toRingHom)).comp
        (TrivSqZeroExt.inlHom (Hol (W u U.1)) (Fin g → Hol (W u U.1))))).symm)).symm
abbrev sec0 (U : A.left.affineOpens) : TU U ⟶ (diagExt ℂ (Sec (str A) U.1)).thick (affPt (str A) U) (affPt_w _ U) :=
  (diagExt ℂ (Sec (str A) U.1)).secHom (affPt_w _ U) (diagExt ℂ _).i fun _ => rfl
abbrev sec1 (U : A.left.affineOpens) : TU U ⟶ (diagExt ℂ (Sec (str A) U.1)).thick (affPt (str A) U) (affPt_w _ U) :=
  (diagExt ℂ (Sec (str A) U.1)).secHom (affPt_w _ U) (diagSec ℂ _) (fst_derSec _)
def i0 (U : A.left.affineOpens) : Hol (W u U.1) →+* TrivSqZeroExt (Hol (W u U.1)) (Fin g → Hol (W u U.1)) :=
  (TrivSqZeroExt.inlHom _ _).comp (Charts.sh (K := ch u) (l := 0) (k := U) (k' := U) le_rfl)
end GlobalTheory.PerLink


