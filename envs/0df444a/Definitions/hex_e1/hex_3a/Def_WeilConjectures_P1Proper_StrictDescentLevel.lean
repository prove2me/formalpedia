-- Prove2me | Definitions.hex_e1.hex_3a.Def_WeilConjectures_P1Proper_StrictDescentLevel
-- name    : WeilConjectures_P1Proper_StrictDescentLevel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:34.789213+00:00
-- url     : https://prove2.me/theorems/e13ad14a-faf3-5ad3-942e-7f4d92daa550
-- title:
--   Henselized local rings of étale neighbourhoods and the strict henselization
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An affine étale neighbourhood of $\bar s$ (Lean `ANbhd s`) is an étale $A$-algebra $R$ with $\psi:R\to\Omega$ compatible with $\bar s$; $\mathfrak q=\ker\psi$, $B=R_{\mathfrak q}$, and $B^h$ is the henselization of $(B,\mathfrak m_B)$. The file introduces `ANbhd`, the maps $\iota:R\to O^{sh}$, $\mathfrak q$, $B$, `toOSh`: $B\to O^{sh}$ (local and faithfully flat), $B^h$, `toOShh`: $B^h\to O^{sh}$, morphisms of neighbourhoods (`Hom`) with the induced local maps `locMap` $B\to B_2$ and algebra structure `algBh₂`, and the algebra structures `algA`, `algKR`, `algK` over $A$ and over a field $K$ (for which $R$ is étale over $A$ and $B$ essentially of finite type over $K$).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS) and Lemma 33.1 (tag 04HX), p. 45. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.5 (tag 0A04), p. 36. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a7.hex_97.Def_WeilConjectures_ArtinApprox_AlgPSCompletion
import Definitions.hex_0d.hex_20.Def_WeilConjectures_ArtinApprox_ChainRule
import Definitions.hex_d0.hex_9f.Def_WeilConjectures_ArtinApprox_Induction
import Definitions.hex_0f.hex_fc.Def_WeilConjectures_ArtinApprox_Lemma512
import Definitions.hex_03.hex_1c.Def_WeilConjectures_ArtinApprox_Lemma512Generic
import Definitions.hex_84.hex_50.Def_WeilConjectures_ArtinApprox_Lemma512Restrict
import Definitions.hex_f0.hex_d6.Def_WeilConjectures_ArtinApprox_PolyCoeffs
import Definitions.hex_05.hex_5e.Def_WeilConjectures_ArtinApprox_ReductionMain
import Definitions.hex_63.hex_76.Def_WeilConjectures_ArtinApprox_ReductionPoint
import Definitions.hex_d4.hex_4e.Def_WeilConjectures_ArtinApprox_Tougeron
import Definitions.hex_b9.hex_0d.Def_WeilConjectures_Etale_HenselNoethStrict
import Definitions.hex_6b.hex_9d.Def_WeilConjectures_P1Proper_ApproxE6
import Definitions.hex_e9.hex_f7.Def_WeilConjectures_P1Proper_ApproxE6Complete
import Definitions.hex_1e.hex_d8.Def_WeilConjectures_P1Proper_ApproxE6Strict
import Definitions.hex_f9.hex_aa.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCovers
import Definitions.hex_94.hex_c3.Def_WeilConjectures_P1Proper_Etaleness
import Definitions.hex_d4.hex_20.Def_WeilConjectures_P1Proper_LimitDescent
import Definitions.hex_0c.hex_2d.Def_WeilConjectures_P1Proper_ThickenSystem

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Henselized local rings of étale neighbourhoods and the strict henselization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.StrictDescent

open WeilConjectures.Etale WeilConjectures.Etale.HenselNoeth WeilConjectures.Etale.Henselization WeilConjectures.ArtinApprox WeilConjectures.P1Proper.ApproxE6

set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- An affine étale neighbourhood of a geometric point of `Spec A`. -/
structure ANbhd where

  R : CommRingCat.{0}

  φ : CommRingCat.of A ⟶ R
  [etale : Etale (Spec.map φ)]

  ψ : R ⟶ CommRingCat.of Ω
  h : Spec.map ψ ≫ Spec.map φ = s

attribute [instance] ANbhd.etale

namespace ANbhd

variable {s} (N : ANbhd s)

/-- The map from the étale algebra to `O^sh`. -/
abbrev ι : N.R ⟶ OSh s := ιR s N.R (Spec.map N.φ) N.ψ N.h

/-- The prime `ker ψ`. -/
abbrev q : Ideal N.R := RingHom.ker N.ψ.hom

/-- `ker ψ` is prime. Registered as an instance. -/
instance instIsPrimeCarrierRQ : N.q.IsPrime := RingHom.ker_isPrime _

/-- The localization `R_q`. -/
abbrev B : Type := Localization.AtPrime N.q

lemma ι_shToΩ (r : N.R) : shToΩ s (N.ι r) = N.ψ r := by
  rw [← CommRingCat.comp_apply, ιR_shToΩ]

lemma isUnit_ι (r : N.R) (hr : r ∈ N.q.primeCompl) : IsUnit (N.ι r) :=
  isUnit_of_shToΩ_ne_zero s _ (by rw [N.ι_shToΩ]; exact hr)

/-- The map `R_q → O^sh`. -/
def toOSh : N.B →+* OSh s :=
  IsLocalization.lift (M := N.q.primeCompl) (S := N.B) (g := N.ι.hom) fun y ↦ N.isUnit_ι y y.2

lemma toOSh_algebraMap (r : N.R) : N.toOSh (algebraMap N.R N.B r) = N.ι r :=
  IsLocalization.lift_eq _ _

lemma toOSh_comp : N.toOSh.comp (algebraMap N.R N.B) = N.ι.hom :=
  RingHom.ext N.toOSh_algebraMap

/-- The `R_q`-algebra structure on `O^sh`. Registered as an instance. -/
instance instAlgebraBCarrierOSh : Algebra N.B (OSh s) := N.toOSh.toAlgebra

/-- `R_q → O^sh` is local. Registered as an instance. -/
instance isLocalHom_toOSh : IsLocalHom N.toOSh := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective N.q.primeCompl x
  have e : N.toOSh (IsLocalization.mk' N.B r t) * N.ι t = N.ι r := by
    rw [← toOSh_algebraMap, ← toOSh_algebraMap, ← map_mul, IsLocalization.mk'_spec]
  have hr : IsUnit (N.ι r) := e ▸ hx.mul (N.isUnit_ι t t.2)
  have hψ : N.ψ r ≠ 0 := by
    have := (shToΩ_isUnit_iff s _).1 hr
    rwa [N.ι_shToΩ] at this
  exact (IsLocalization.AtPrime.isUnit_mk'_iff N.B N.q r t).2 hψ

/-- The algebra map `R_q → O^sh` is local. Registered as an instance. -/
instance instIsLocalHomBCarrierOShRingHomAlgebraMap : IsLocalHom (algebraMap N.B (OSh s)) := N.isLocalHom_toOSh

/-- `O^sh` is flat over `R_q`. Registered as an instance. -/
instance flat_toOSh : Module.Flat N.B (OSh s) := by
  letI : Algebra N.R (OSh s) := N.ι.hom.toAlgebra
  haveI : IsScalarTower N.R N.B (OSh s) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (N.toOSh_algebraMap r).symm
  haveI : Module.Flat N.R (OSh s) := flat_ιR s N.R _ N.ψ N.h
  exact (Module.flat_iff_of_isLocalization N.B N.q.primeCompl (OSh s)).2 inferInstance

lemma faithfullyFlat_toOSh : N.toOSh.FaithfullyFlat :=
  (Module.FaithfullyFlat.of_flat_of_isLocalHom : Module.FaithfullyFlat N.B (OSh s))

lemma map_maximalIdeal_le :
    (maximalIdeal N.B).map (algebraMap N.B (OSh s)) ≤ maximalIdeal (OSh s) :=
  ((local_hom_TFAE (algebraMap N.B (OSh s))).out 0 2).mp N.isLocalHom_toOSh

/-- The henselization of `R_q`. -/
abbrev Bh : Type := pairHenselization (maximalIdeal N.B)

/-- The map from the henselization of `R_q` to `O^sh`. -/
def toOShh : N.Bh →ₐ[N.B] OSh s := pairHenselizationLift N.map_maximalIdeal_le

lemma toOShh_algebraMap (b : N.B) : N.toOShh (algebraMap N.B N.Bh b) = N.toOSh b :=
  N.toOShh.commutes b

lemma toOShh_comp : N.toOShh.toRingHom.comp (algebraMap N.B N.Bh) = N.toOSh :=
  RingHom.ext N.toOShh_algebraMap

variable {N} {N₂ : ANbhd s}

/-- Morphisms of affine étale neighbourhoods. -/
abbrev Hom (N₂ N : ANbhd s) :=
  specNbhd s N₂.R (Spec.map N₂.φ) N₂.ψ N₂.h ⟶ specNbhd s N.R (Spec.map N.φ) N.ψ N.h

lemma nbhdHom_comp_ψ (b : Hom N₂ N) : nbhdHom b ≫ N₂.ψ = N.ψ := by
  ext r
  rw [CommRingCat.comp_apply, ← N₂.ι_shToΩ, ← N.ι_shToΩ, nbhdHom_ιR_apply]

lemma q_eq_comap (b : Hom N₂ N) : N.q = N₂.q.comap (nbhdHom b).hom := by
  rw [RingHom.comap_ker, ← CommRingCat.hom_comp, nbhdHom_comp_ψ]

/-- The local map `R_q → R₂_q₂` induced by a morphism of neighbourhoods. -/
def locMap (b : Hom N₂ N) : N.B →+* N₂.B :=
  Localization.localRingHom N.q N₂.q (nbhdHom b).hom (q_eq_comap b)

/-- The induced map of localizations is local. Registered as an instance. -/
instance instIsLocalHomBRingHomLocMap (b : Hom N₂ N) : IsLocalHom (locMap b) :=
  Localization.isLocalHom_localRingHom _ _ _ _

lemma toOSh_comp_locMap (b : Hom N₂ N) : N₂.toOSh.comp (locMap b) = N.toOSh := by
  refine IsLocalization.ringHom_ext N.q.primeCompl (RingHom.ext fun r ↦ ?_)
  simp only [RingHom.comp_apply, locMap, Localization.localRingHom_to_map, toOSh_algebraMap]
  exact nbhdHom_ιR_apply b r

/-- The `R_q`-algebra structure on the henselization of `R₂_q₂`. -/
abbrev algBh₂ (b : Hom N₂ N) : Algebra N.B N₂.Bh :=
  ((algebraMap N₂.B N₂.Bh).comp (locMap b)).toAlgebra

variable (N) (K : Type) [Field K] [Algebra K A]

/-- The `A`-algebra structure on the étale algebra. -/
abbrev algA : Algebra A N.R := N.φ.hom.toAlgebra

/-- The `K`-algebra structure on the étale algebra. -/
abbrev algKR : Algebra K N.R := (N.φ.hom.comp (algebraMap K A)).toAlgebra

/-- The `K`-algebra structure on `R_q`. -/
abbrev algK : Algebra K N.B := letI := N.algKR K; inferInstance

lemma etale_A : letI := N.algA; Algebra.Etale A N.R := by
  letI := N.algA
  exact RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp N.etale)

variable [Algebra.FiniteType K A]

lemma essFiniteType_K : letI := N.algK K; Algebra.EssFiniteType K N.B := by
  letI := N.algA
  letI := N.algKR K
  haveI : IsScalarTower K A N.R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI := N.etale_A
  haveI : Algebra.FiniteType A N.R := inferInstance
  haveI : Algebra.FiniteType K N.R := Algebra.FiniteType.trans (S := A) ‹_› ‹_›
  exact Algebra.EssFiniteType.comp K N.R N.B

end ANbhd

end WeilConjectures.P1Proper.StrictDescent


