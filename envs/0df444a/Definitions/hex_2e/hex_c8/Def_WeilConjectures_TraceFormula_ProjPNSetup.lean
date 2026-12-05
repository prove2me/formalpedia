-- Prove2me | Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup
-- name    : WeilConjectures_TraceFormula_ProjPNSetup
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:53:53.041798+00:00
-- url     : https://prove2.me/theorems/2ec8b242-2efc-5821-971c-47bea5fc80da
-- title:
--   Projective space over a ring
-- statement:
--   `PS R N` $=\operatorname{Proj}R[X_0,\dots,X_N]$ is quasi-compact and quasi-separated, and $\mathbb P^0_R\cong\operatorname{Spec}R$; `κO t` is the residue field of $\mathcal O^{sh}_t$, and projective space over it is a closed subscheme of projective space over $\mathcal O^{sh}_t$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_23.Def_WeilConjectures_TraceFormula_ProjGoodFinite
import Definitions.hex_63.hex_ac.Def_WeilConjectures_TraceFormula_ProjP1NInduction
import Theorems.hex_b0.hex_c3.Thm_AlgebraicGeometry_ProjSpace_isPullback_map

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Projective space over a ring -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale MvPolynomial HomogeneousLocalization

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Projective space `Proj R[X₀, …, X_N]` over `R`. -/
abbrev PS (R : Type) [CommRing R] (N : ℕ) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)

section Basic

variable (R : Type) [CommRing R] (N : ℕ)

/-- Projective space over a ring is quasi-compact. Registered as an instance. -/
instance instCompactSpaceCarrierCarrierCommRingCatPS : CompactSpace (PS R N) := QuasiCompact.compactSpace_of_compactSpace (ProjSpace.π R N)

/-- Projective space over a ring is quasi-separated. Registered as an instance. -/
instance instQuasiSeparatedSpaceCarrierCarrierCommRingCatPS : QuasiSeparatedSpace (PS R N) := quasiSeparatedSpace_of_quasiSeparated (ProjSpace.π R N)

lemma basicOpen_X_zero :
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 1) R) (X 0) = ⊤ := by
  have h := Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin 1) R)
    (fun j : Fin 1 ↦ (X j : MvPolynomial (Fin 1) R)) (ProjSpace.irrelevant_le_span_X R 0)
  simpa only [iSup_unique, Fin.default_eq_zero] using h

lemma bijective_algebraMap_away_zero :
    Function.Bijective (algebraMap R (Away (MvPolynomial.homogeneousSubmodule (Fin 1) R)
      (X 0 : MvPolynomial (Fin 1) R))) := by
  constructor
  · intro a b hab
    rw [← sub_eq_zero, ← map_sub] at hab
    rw [← sub_eq_zero]
    have h1 := congrArg HomogeneousLocalization.val hab
    rw [HomogeneousLocalization.val_zero, ProjSpace.val_algebraMap,
      IsLocalization.map_eq_zero_iff (Submonoid.powers (X 0 : MvPolynomial (Fin 1) R))] at h1
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := h1
    have hC : MvPolynomial.C (a - b) = (0 : MvPolynomial (Fin 1) R) :=
      (isRegular_X_pow (n := (0 : Fin 1)) k).left (by simpa using hk)
    exact MvPolynomial.C_injective _ _ (hC.trans (map_zero _).symm)
  · intro z
    have h := ProjSpace.adjoin_range_ratio R 0 0
    have hr : Set.range (ProjSpace.ratio R 0 0) = {1} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl⟩
        rw [Fin.fin_one_eq_zero j, ProjSpace.ratio_self]
      · rintro rfl
        exact ⟨0, ProjSpace.ratio_self R 0 0⟩
    rw [hr, Algebra.adjoin_singleton_one] at h
    have hz : z ∈ (⊥ : Subalgebra R _) := h ▸ Algebra.mem_top
    exact Algebra.mem_bot.1 hz

/-- `ℙ⁰_R ⟶ Spec R` is an isomorphism. Registered as an instance. -/
instance isIso_π_zero : IsIso (ProjSpace.π R 0) := by
  let ι := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 1) R) (X 0)
    (ProjSpace.X_mem_one R 0 0) one_pos
  have : IsIso ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by
    rw [Proj.opensRange_awayι, basicOpen_X_zero])
  have hc := ProjSpace.awayι_comp_π R 0 0
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap R (Away
      (MvPolynomial.homogeneousSubmodule (Fin 1) R) (X 0 : MvPolynomial (Fin 1) R))))) := by
    have : IsIso (CommRingCat.ofHom (algebraMap R (Away
        (MvPolynomial.homogeneousSubmodule (Fin 1) R) (X 0 : MvPolynomial (Fin 1) R)))) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (bijective_algebraMap_away_zero R)
    infer_instance
  have : IsIso (ι ≫ ProjSpace.π R 0) := by rw [hc]; infer_instance
  exact IsIso.of_isIso_comp_left ι (ProjSpace.π R 0)

end Basic

section OSh

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (t : Spec (.of Ω) ⟶ Spec (.of A))

/-- The residue field of the strict henselization at `t`. -/
abbrev κO : Type := OSh t ⧸ IsLocalRing.maximalIdeal (OSh t)

lemma isPullback_PS_tc (N : ℕ) :
    IsPullback (ProjSpace.map A (OSh t) N) (ProjSpace.π (OSh t) N) (ProjSpace.π A N) (tc t) := by
  have h := ProjSpace.isPullback_map A (OSh t) N
  rwa [P1BaseChange.specMap_algebraMap_OSh] at h

/-- Projective space over `κO t` is a closed subscheme of projective space over the strict henselization. Registered as an instance. -/
instance isClosedImmersion_map_κO (N : ℕ) : IsClosedImmersion (ProjSpace.map (OSh t) (κO t) N) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (ProjSpace.isPullback_map (OSh t) (κO t) N).flip
    (IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective)

end OSh

end WeilConjectures.TraceFormula.Proj


