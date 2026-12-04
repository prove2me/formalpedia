-- Prove2me | Definitions.hex_03.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRealisationIndepAinfModel
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRealisationIndepAinfModel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:48:23.103656+00:00
-- url     : https://prove2.me/theorems/031c22e5-e66e-56f5-b474-1eff9233ea55
-- title:
--   Etale Realisation Indep Ainf Model
-- statement:
--   Definitions and structural lemmas for Etale Realisation Indep Ainf Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleRealisationIndepAinfModel.lean

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Theorems.hex_d4.hex_7a.Thm_P2M_GlobalTheory_Prism_Delta_map___of_map___51a3f1233256

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.Prism.ModelChange
def Via {B C : Type} [CommRing B] [CommRing C] (_g : B →+* C) (Q : Type) : Type := Q
instance instAddCommGroupVia {B C : Type} [CommRing B] [CommRing C] (g : B →+* C) (Q : Type)
    [AddCommGroup Q] : AddCommGroup (Via g Q) := ‹AddCommGroup Q›
instance instModuleVia {B C : Type} [CommRing B] [CommRing C] (g : B →+* C) (Q : Type) [AddCommGroup Q]
    [Module C Q] : Module B (Via g Q) := Module.compHom Q g
variable {l : ℕ} [Fact l.Prime] {K : FinExt l}
theorem torsionFree_of_equiv {P : Obj l ↥(OL K)} (e : P.A ≃+* Ainf l) (x : P.A) (h : (l : P.A) * x = 0) :
    x = 0 :=
  e.injective (by rw [map_zero]; apply ainf_torsionFree; rw [← map_natCast e, ← map_mul, h, map_zero])
def toAinf {P : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l} (H : IsAinf K P e) : Hom P (ainfObj K) where
  f := e.toRingHom
  f_δ := P.D.map_δ_of_map_φ (ainfObj K).D ainf_torsionFree _ fun a => H.e_φ a
  f_I a ha := ((isAinf_ainfObj K).e_I (e a)).2 ((H.e_I a).1 ha)
  f_str r a h := ((isAinf_ainfObj K).mk_eq_str_iff r (e a)).2 ((H.mk_eq_str_iff r a).1 h)
def ofAinf {P : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l} (H : IsAinf K P e) : Hom (ainfObj K) P where
  f := e.symm.toRingHom
  f_δ := (ainfObj K).D.map_δ_of_map_φ P.D (torsionFree_of_equiv e) _ fun a => e.injective
      ((e.apply_symm_apply _).trans ((congrArg WittVector.frobenius (e.apply_symm_apply (a : Ainf l))).symm.trans
        (H.e_φ _).symm))
  f_I a ha := (H.e_I _).2
      ((congrArg (Per.θ l) (e.apply_symm_apply (a : Ainf l))).trans (((isAinf_ainfObj K).e_I a).1 ha))
  f_str r a h := (H.mk_eq_str_iff r _).2
      ((congrArg (Per.θ l) (e.apply_symm_apply (a : Ainf l))).trans (((isAinf_ainfObj K).mk_eq_str_iff r a).1 h))
variable {T : Type} [AddCommGroup T] [Module ℤ_[l] T]
def jOfModel {M : FCrys l ↥(OL K)} {P P' : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l} {e' : P'.A ≃+* Ainf l}
    (c : Hom P P') (hc : ∀ a, e' (c.f a) = e a)
    (j' : M.M P' →ₛₗ[(inclW l).comp e'.toRingHom] (WCb l ⊗[ℤ_[l]] T)) :
    M.M P →ₛₗ[(inclW l).comp e.toRingHom] (WCb l ⊗[ℤ_[l]] T) where
  toFun x := j' (M.tr c x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' a x := by
    rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
    change inclW l (e' (c.f a)) • _ = inclW l (e a) • _
    rw [hc]
end GlobalTheory.Prism.ModelChange


