-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Univ.LevelModelU.exists_cmp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T15:44:32.509147+00:00
-- url     : https://prove2.me/submissions/ab756bf6-532e-4d29-9949-492d3fca2fc7

import Mathlib
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_5d.hex_a0.Def_WeilConjectures_TraceFormula_CorollaryLamAlg
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_1c.hex_1d.Def_WeilConjectures_TraceFormula_CorollaryUnivMain
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Definitions.hex_06.hex_63.Def_WeilConjectures_TraceFormula_ModuleComplexesHeavy1
import Definitions.hex_b6.hex_f7.Def_WeilConjectures_TraceFormula_ModuleComplexesHeavy2
import Theorems.hex_c2.hex_13.Thm_WeilConjectures_TraceFormula_Model_Cx_exists_lift
import Theorems.hex_81.hex_c6.Thm_WeilConjectures_TraceFormula_Model_hEquiv_of_isQIso
import Theorems.hex_86.hex_9c.Thm_WeilConjectures_TraceFormula_Univ_isQIso_tildeU

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Univ.LevelModelU.exists_cmp`

SGA 4½, Rapport sur la formule des traces, 4.11 (bounded complexes of finite free ℤ/ℓ^{ν+1}-modules). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal

namespace Cx

universe u v v'

variable {R : Type u} [CommRing R] {C : Cx.{u, v} R} {D : Cx.{u, v'} R}

end Cx

section Tilde

variable {R A : Type} [CommRing R] [CommRing A] (σ : R →+* A)

variable {σ}

variable (hσ : Function.Surjective σ)
include hσ

lemma exists_comp_eq {n : ℕ} (v : Fin n → A) : ∃ w : Fin n → R, σ ∘ w = v :=
  ⟨fun b ↦ (hσ (v b)).choose, funext fun b ↦ (hσ (v b)).choose_spec⟩

variable {r r' : ℕ → ℕ} {C : MatCx R r} {D : MatCx R r'}

omit hσ in
lemma map_mulVec_comp {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) (w : Fin n → R) :
    M.map σ *ᵥ (σ ∘ w) = σ ∘ (M *ᵥ w) :=
  funext fun j ↦ (RingHom.map_mulVec σ M w j).symm

end Tilde

end WeilConjectures.TraceFormula.Model

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal

universe u

variable (ℓ : ℕ) [Fact ℓ.Prime]


variable {ℓ}

omit [Fact ℓ.Prime] in
lemma redZ_surjective (ν : ℕ) : Function.Surjective (redZ (ℓ := ℓ) ν) :=
  ZMod.ringHom_surjective _

variable {ν : ℕ} {L : Cx.{0, 0} (ZMod (ℓ ^ (ν + 1)))} {N : ℕ}

variable {L₁ : Cx.{0, 0} (ZMod (ℓ ^ (ν + 1 + 1)))} [∀ i, Module.Flat (ZMod (ℓ ^ (ν + 1 + 1))) (L₁.X i)]

end WeilConjectures.TraceFormula.Model

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal

universe u

section Mat

variable {R : Type u} [CommRing R] {r r' r'' : ℕ → ℕ}

variable {C : MatCx R r} {D : MatCx R r'} {E : MatCx R r''}

lemma lin_mat (g : ∀ i, C.toCx.X i →ₗ[R] D.toCx.X i) (i : ℕ) (x : C.toCx.X i) :
    lin (C := C) (D := D) (mat g) i x = g i x :=
  LinearMap.toMatrix'_mulVec (g i) x

lemma mat_ext {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v ↦ by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

lemma mat_mulVec (g : ∀ i, C.toCx.X i →ₗ[R] D.toCx.X i) (i : ℕ) (v : Fin (r i) → R) :
    mat g i *ᵥ v = g i v :=
  LinearMap.toMatrix'_mulVec (g i) v

lemma isHom_mat {g : ∀ i, C.toCx.X i →ₗ[R] D.toCx.X i} (hg : Cx.IsChain C.toCx D.toCx g) :
    IsHom C D (mat g) := fun i ↦ mat_ext fun v ↦ by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mat_mulVec, mat_mulVec]
  exact hg i v

lemma isChain_mat_lin {g : ∀ i, C.toCx.X i →ₗ[R] D.toCx.X i} (hg : Cx.IsChain C.toCx D.toCx g) :
    Cx.IsChain C.toCx D.toCx (lin (mat g)) :=
  hg.congr fun i x ↦ (lin_mat g i x).symm

lemma toCx_bound {N : ℕ} (hr : ∀ i, N < i → r i = 0) :
    ∀ i, N < i → Subsingleton (C.toCx.X i) := fun i hi ↦ by
  change Subsingleton (Fin (r i) → R)
  rw [hr i hi]
  infer_instance

instance instProjectiveXToCx (i : ℕ) : Module.Projective R (C.toCx.X i) :=
  inferInstanceAs (Module.Projective R (Fin (r i) → R))

end Mat

end WeilConjectures.TraceFormula.Model

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model

universe u u' v v' w w'

section Tilde

variable {R A : Type} [CommRing R] [CommRing A] (σ : R →+* A)

variable {σ}

lemma tildeU_comp {n : ℕ} {M : Type w} [AddCommGroup M] [Module A M] (g : (Fin n → R) →ₛₗ[σ] M)
    (w : Fin n → R) : tildeU σ g (σ ∘ w) = g w := by
  have hw : w = ∑ b, w b • (Pi.single b 1 : Fin n → R) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hw]
  rw [map_sum, tildeU, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smulₛₗ]
  rfl

variable (hσ : Function.Surjective σ)
include hσ

variable {r r' : ℕ → ℕ} {C : MatCx R r} {D : MatCx R r'}

lemma isChain_tildeU {L : Cx.{0, w} A} {g : ∀ i, (Fin (r i) → R) →ₛₗ[σ] L.X i}
    (hg : Cx.IsChain C.toCx L g) :
    Cx.IsChain (C.map σ).toCx L fun i ↦ tildeU σ (n := r i) (g i) := fun i v ↦ by
  obtain ⟨w, rfl⟩ := exists_comp_eq hσ v
  change tildeU σ (g (i + 1)) ((C.d i).map σ *ᵥ (σ ∘ w)) = L.d i (tildeU σ (g i) (σ ∘ w))
  rw [map_mulVec_comp, tildeU_comp, tildeU_comp]
  exact hg i w

end Tilde

end WeilConjectures.TraceFormula.Univ

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Minimal WeilConjectures.TraceFormula.Lam

universe u w

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {ν : ℕ} {L : Cx.{0, w} (ZMod (ℓ ^ (ν + 1)))} {N : ℕ}

variable {L₁ : Cx.{0, w} (ZMod (ℓ ^ (ν + 1 + 1)))}

omit [Fact ℓ.Prime] in
lemma LevelModelU.isChain_ut (P₁ : LevelModelU L₁ N)
    {ρ : ∀ i, L₁.X i →ₛₗ[redZ (ℓ := ℓ) ν] L.X i} (hρ : Cx.IsChain L₁ L ρ) :
    Cx.IsChain (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx L (P₁.ut ρ) :=
  isChain_tildeU (redZ_surjective ν) (P₁.hu.comp hρ)

omit [Fact ℓ.Prime] in
/-- **Comparison of levels** (SGA 4½, Rapport 4.11): the reduction of the model of level `ν + 1` is homotopy
equivalent to the model of level `ν`, compatibly with the maps to `L`. -/
theorem _root_.solution [∀ i, Module.Flat (ZMod (ℓ ^ (ν + 1 + 1))) (L₁.X i)]
    (P : LevelModelU L N) (P₁ : LevelModelU L₁ N)
    {ρ : ∀ i, L₁.X i →ₛₗ[redZ (ℓ := ℓ) ν] L.X i} (hρ : Cx.IsChain L₁ L ρ)
    (hs : ∀ i, Function.Surjective (ρ i))
    (hk : ∀ i x, ρ i x = 0 → ∃ y, x = ((ℓ : ZMod (ℓ ^ (ν + 1 + 1))) ^ (ν + 1)) • y)
    (hL₁ : ∃ M, ∀ i, M < i → Subsingleton (L₁.X i)) :
    ∃ K : HEquiv (P₁.C.map (redZ (ℓ := ℓ) ν)) P.C,
      Cx.Htp (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx L
        (fun i ↦ (P.u i).comp (lin (C := P₁.C.map (redZ (ℓ := ℓ) ν)) (D := P.C) K.f i))
        (P₁.ut ρ) := by
  obtain ⟨M, hM⟩ := hL₁
  have hut := P₁.isChain_ut hρ
  have hqt : Cx.IsQIso (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx L (P₁.ut ρ) :=
    isQIso_tildeU (redZ_surjective ν) (by rw [map_pow, map_natCast, natCast_pow_self])
      (M := max N M) (fun i hi ↦ P₁.r_eq_zero i (by omega))
      (fun i hi ↦ hM i (by omega)) P₁.hu P₁.hq hρ hs hk
  obtain ⟨f, hf, hff⟩ := Cx.exists_lift (toCx_bound (C := P₁.C.map (redZ (ℓ := ℓ) ν))
    P₁.r_eq_zero) P.hu P.hq hut
  have hfq : Cx.IsQIso (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx P.C.toCx f :=
    Cx.IsQIso.of_comp_left hf P.hu (hqt.of_htp hut (hf.comp P.hu) hff.symm) P.hq
  have hfq' : Cx.IsQIso (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx P.C.toCx (lin (mat f)) :=
    hfq.of_htp hf (isChain_mat_lin hf) (Cx.Htp.of_eq fun i x ↦ (lin_mat f i x).symm)
  obtain ⟨K, hK⟩ := hEquiv_of_isQIso P₁.r_eq_zero P.r_eq_zero (isHom_mat hf) hfq'
  refine ⟨K, hff.congr (fun i x ↦ ?_) fun _ _ ↦ rfl⟩
  change P.u i (f i x) = P.u i (lin (C := P₁.C.map (redZ (ℓ := ℓ) ν)) (D := P.C) K.f i x)
  rw [hK, lin_mat]

end WeilConjectures.TraceFormula.Univ
