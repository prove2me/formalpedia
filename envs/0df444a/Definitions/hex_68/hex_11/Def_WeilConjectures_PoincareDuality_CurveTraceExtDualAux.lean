-- Prove2me | Definitions.hex_68.hex_11.Def_WeilConjectures_PoincareDuality_CurveTraceExtDualAux
-- name    : WeilConjectures_PoincareDuality_CurveTraceExtDualAux
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:57:23.798337+00:00
-- url     : https://prove2.me/theorems/6811c6a3-a64c-549e-901e-f5ccef68fc9a
-- title:
--   Short exact sequences of coefficient groups
-- statement:
--   The sequences $0\to\mathbb Z\xrightarrow{\ell^{\nu+1}}\mathbb Z\to\Lambda_\nu\to0$ and $0\to\Lambda_\nu\to\mathbb Q_\ell/\mathbb Z_\ell\xrightarrow{\ell^{\nu+1}}\mathbb Q_\ell/\mathbb Z_\ell\to0$, as groups and as constant sheaves; $\Lambda_\nu$ is the $\ell^{\nu+1}$-torsion of $\mathbb Q_\ell/\mathbb Z_\ell$ (`jIso`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ba.hex_62.Def_WeilConjectures_Etale_DivisorSequence
import Definitions.hex_df.hex_14.Def_WeilConjectures_Etale_ExtTorsDuality
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement
import Definitions.hex_82.hex_8d.Def_WeilConjectures_PoincareDuality_PadicPairing
import Definitions.hex_a4.hex_df.Def_WeilConjectures_PoincareDuality_TraceFKQDivisible
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Short exact sequences of coefficient groups -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.ExtQ

open WeilConjectures.Etale WeilConjectures.Etale.ExtTors
open WeilConjectures.TraceFormula.Assembly (iotaLam mulEll mulEll_intCast)

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma ell_pow_ne_zero (k : ℕ) : ℓ ^ k ≠ 0 := pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero

/-- The group `ℤ`. -/
abbrev ZAb : Ab.{1} := AddCommGrpCat.of (ULift.{1} ℤ)

/-- Reduction `ℤ ⟶ Λ_ν`. -/
def piAb (ν : ℕ) : ZAb ⟶ Lam.{0} ℓ ν :=
  AddCommGrpCat.ofHom
    { toFun := fun k ↦ ULift.up ((k.down : ℤ) : ZMod (ℓ ^ (ν + 1)))
      map_zero' := ULift.ext _ _ Int.cast_zero
      map_add' := fun a b ↦ ULift.ext _ _ (Int.cast_add _ _) }

lemma piAb_apply (ν : ℕ) (k : ℤ) : (piAb ℓ ν (ULift.up k)).down = (k : ZMod (ℓ ^ (ν + 1))) := rfl

lemma nsmul_apply_ab {M : Ab.{1}} (N : ℕ) (z : ToType M) : (N • 𝟙 M) z = N • z := by
  simp [AddCommGrpCat.hom_nsmul]

lemma piAb_zero (ν : ℕ) : ((ℓ ^ (ν + 1)) • 𝟙 ZAb) ≫ piAb ℓ ν = 0 := by
  ext ⟨k⟩
  apply ULift.ext
  rw [ConcreteCategory.comp_apply, nsmul_apply_ab, piAb_apply]
  change (((ℓ ^ (ν + 1)) • k : ℤ) : ZMod (ℓ ^ (ν + 1))) = 0
  rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

/-- The short complex `ℤ ⟶ ℤ ⟶ Λ_ν` given by `ℓ^{ν+1}` and reduction. -/
abbrev SAb (ν : ℕ) : ShortComplex Ab.{1} :=
  ShortComplex.mk ((ℓ ^ (ν + 1)) • 𝟙 ZAb) (piAb ℓ ν) (piAb_zero ℓ ν)

lemma SAb_shortExact (ν : ℕ) : (SAb ℓ ν).ShortExact where
  exact := by
    rw [ShortComplex.ab_exact_iff]
    rintro ⟨x⟩ hx
    have h0 : ((x : ℤ) : ZMod (ℓ ^ (ν + 1))) = 0 := congrArg ULift.down hx
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x _).1 h0
    refine ⟨ULift.up c, ULift.ext _ _ ?_⟩
    change (((ℓ ^ (ν + 1)) • 𝟙 ZAb) (ULift.up c)).down = x
    rw [nsmul_apply_ab]
    change (ℓ ^ (ν + 1)) • c = x
    rw [nsmul_eq_mul, hc]
  mono_f := by
    rw [AddCommGrpCat.mono_iff_injective]
    rintro ⟨a⟩ ⟨b⟩ h
    have h' := congrArg ULift.down h
    change (((ℓ ^ (ν + 1)) • 𝟙 ZAb) (ULift.up a)).down =
      (((ℓ ^ (ν + 1)) • 𝟙 ZAb) (ULift.up b)).down at h'
    rw [nsmul_apply_ab, nsmul_apply_ab] at h'
    change (ℓ ^ (ν + 1)) • a = (ℓ ^ (ν + 1)) • b at h'
    rw [nsmul_eq_mul, nsmul_eq_mul] at h'
    exact ULift.ext _ _ (mul_left_cancel₀ (by exact_mod_cast ell_pow_ne_zero ℓ (ν + 1)) h')
  epi_g := by
    rw [AddCommGrpCat.epi_iff_surjective]
    rintro ⟨y⟩
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective y
    exact ⟨ULift.up k, ULift.ext _ _ hk⟩

variable (X : Scheme.{0})

/-- The constant sheaf functor on `X`. -/
abbrev F : Ab.{1} ⥤ SmallEtaleAbelianSheaf X := constantSheaf (smallEtaleSiteTopology X) Ab.{1}

lemma F_map_nsmul (A : Ab.{1}) (N : ℕ) : (F X).map (N • 𝟙 A) = N • 𝟙 ((F X).obj A) := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]

/-- Reduction `ℤ ⟶ Λ_ν` of constant sheaves. -/
abbrev piSh (ν : ℕ) : (F X).obj ZAb ⟶ const X (Lam.{0} ℓ ν) := (F X).map (piAb ℓ ν)

lemma piSh_zero (ν : ℕ) : ((ℓ ^ (ν + 1)) • 𝟙 ((F X).obj ZAb)) ≫ piSh ℓ X ν = 0 := by
  rw [← F_map_nsmul, ← Functor.map_comp, piAb_zero, Functor.map_zero]

lemma piSh_shortExact (ν : ℕ) : (ShortComplex.mk _ _ (piSh_zero ℓ X ν)).ShortExact := by
  have h := (SAb_shortExact ℓ ν).map_of_exact (F X)
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := (SAb ℓ ν).map (F X)) (S₂ := ShortComplex.mk _ _ (piSh_zero ℓ X ν))
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans ((F_map_nsmul X ZAb _).symm.trans (Category.comp_id _).symm))
      ((Category.id_comp _).trans (Category.comp_id _).symm)) h

lemma inj_epi (ν : ℕ) :
    ∀ I : SmallEtaleAbelianSheaf X, Injective I → Epi ((ℓ ^ (ν + 1)) • 𝟙 I) := fun I hI ↦ by
  have := hI
  exact LambdaInj.epi_nsmul_of_injective (smallEtaleSiteTopology X) I (ell_pow_ne_zero ℓ _)

lemma epi_q (ν : ℕ) : Epi ((ℓ ^ (ν + 1)) • 𝟙 (qSh ℓ X)) := epi_nsmul_qSh ℓ X (ell_pow_ne_zero ℓ _)

/-- The comparison of `Ext` and cohomology from the sequence `ℤ ⟶ ℤ ⟶ Λ_ν`. -/
abbrev stg (ν s : ℕ) := stage (piSh ℓ X ν) (piSh_zero ℓ X ν) (piSh_shortExact ℓ X ν) (inj_epi ℓ X ν) s

/-- The inclusion `ZMod (ℓ^{ν+1}) ⟶ ℚ_ℓ/ℤ_ℓ`. -/
def iotaQ0 (ν : ℕ) : ZMod (ℓ ^ (ν + 1)) →+ QlZl ℓ where
  toFun a := Padic.phi ℓ ν (a.val : ℤ_[ℓ])
  map_zero' := by simp
  map_add' a b := by
    rw [← map_add]
    refine (Padic.phi_eq_iff ℓ ν _ _).2 ?_
    rw [map_add, map_natCast, map_natCast, map_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

lemma iotaQ0_eq (ν : ℕ) (a : ZMod (ℓ ^ (ν + 1))) (b : ℤ_[ℓ])
    (h : PadicInt.toZModPow (ν + 1) b = a) : iotaQ0 ℓ ν a = Padic.phi ℓ ν b :=
  (Padic.phi_eq_iff ℓ ν _ _).2 (by rw [h, map_natCast, ZMod.natCast_zmod_val])

/-- The inclusion `Λ_ν ⟶ ℚ_ℓ/ℤ_ℓ`. -/
def iotaQ (ν : ℕ) : Lam.{0} ℓ ν ⟶ qAb ℓ :=
  AddCommGrpCat.ofHom
    { toFun := fun a ↦ ULift.up (iotaQ0 ℓ ν a.down)
      map_zero' := ULift.ext _ _ (map_zero _)
      map_add' := fun a b ↦ ULift.ext _ _ (map_add _ _ _) }

lemma iotaQ_zero (ν : ℕ) : iotaQ ℓ ν ≫ ((ℓ ^ (ν + 1)) • 𝟙 (qAb ℓ)) = 0 := by
  ext ⟨a⟩
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
    AddCommGrpCat.hom_nsmul, AddMonoidHom.nsmul_apply, AddCommGrpCat.hom_id,
    AddMonoidHom.id_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
  change (ℓ ^ (ν + 1)) • iotaQ0 ℓ ν a = 0
  rw [iotaQ0_eq ℓ ν a (a.val : ℤ_[ℓ]) (by rw [map_natCast, ZMod.natCast_zmod_val]),
    ← map_nsmul, Padic.phi_eq_zero_iff, map_nsmul, map_natCast, ZMod.natCast_zmod_val,
    nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- The short complex `Λ_ν ⟶ ℚ_ℓ/ℤ_ℓ ⟶ ℚ_ℓ/ℤ_ℓ`. -/
abbrev SQ (ν : ℕ) : ShortComplex Ab.{1} :=
  ShortComplex.mk (iotaQ ℓ ν) ((ℓ ^ (ν + 1)) • 𝟙 (qAb ℓ)) (iotaQ_zero ℓ ν)

lemma SQ_exact (ν : ℕ) : (SQ ℓ ν).Exact := by
  rw [ShortComplex.ab_exact_iff]
  rintro ⟨z⟩ hz
  have hz' : (ℓ ^ (ν + 1)) • z = 0 := by
    have := congrArg ULift.down hz
    rw [nsmul_apply_ab] at this
    exact this
  obtain ⟨b, hb⟩ := Padic.exists_phi ℓ ν z hz'
  exact ⟨ULift.up (PadicInt.toZModPow (ν + 1) b),
    ULift.ext _ _ ((iotaQ0_eq ℓ ν _ b rfl).trans hb)⟩

lemma SQ_mono (ν : ℕ) : Mono (iotaQ ℓ ν) := by
  rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero]
  rintro ⟨a⟩ ha
  have h1 : iotaQ0 ℓ ν a = 0 := congrArg ULift.down ha
  rw [iotaQ0_eq ℓ ν a (a.val : ℤ_[ℓ]) (by rw [map_natCast, ZMod.natCast_zmod_val]),
    Padic.phi_eq_zero_iff, map_natCast, ZMod.natCast_zmod_val] at h1
  exact ULift.ext _ _ h1

/-- The constant sheaf `Λ_ν` is the `ℓ^{ν+1}`-torsion of the constant sheaf `ℚ_ℓ/ℤ_ℓ`. -/
def jIso (ν : ℕ) : const X (Lam.{0} ℓ ν) ≅ LambdaInj.tors (qSh ℓ X) (ℓ ^ (ν + 1)) :=
  have := SQ_mono ℓ ν
  IsLimit.conePointUniqueUpToIso
      (KernelFork.mapIsLimit (hc := (SQ_exact ℓ ν).fIsKernel) (G := F X))
      (kernelIsKernel _) ≪≫
    kernelIsoOfEq (F_map_nsmul X (qAb ℓ) (ℓ ^ (ν + 1)))

end WeilConjectures.PoincareDuality.ExtQ


