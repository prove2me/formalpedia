-- Prove2me | Definitions.hex_70.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousHAIff
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousHAIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:34:05.170375+00:00
-- url     : https://prove2.me/theorems/705d9a48-7d72-4ef5-ab5a-c2d8f514b965
-- title:
--   Continuous HAIff
-- statement:
--   Definitions and structural lemmas for Continuous HAIff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightedMeasureSplitting/ContinuousHAIff.lean

import Mathlib
import Definitions.hex_9e.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousTensMap
import Definitions.hex_93.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContSplit
import Theorems.hex_91.hex_61.Thm_Formalism_UG_P_incl_cT_map
import Theorems.hex_25.hex_a4.Thm_PI_UnitaryGroupMassFormula_MeasWCore_splR_apply
import Theorems.hex_4f.hex_86.Thm_PI_UnitaryGroupMassFormula_MeasWCore_splT_apply
import Theorems.hex_18.hex_27.Thm_PI_UnitaryGroupMassFormula_MeasWCore_splT_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.MeasWCore
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures NumberField MeasureTheory Topology
open scoped TensorProduct
section Gen
variable {P Q : Type} [CommRing P] [CommRing Q] {n : ℕ}
def prM (a : Matrix (Fin n) (Fin n) P) (b : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin n) (Fin n) (P × Q) :=
  Matrix.of fun i j => (a i j, b i j)
theorem prM_mul (a a' : Matrix (Fin n) (Fin n) P) (b b' : Matrix (Fin n) (Fin n) Q) :
    prM a b * prM a' b' = prM (a * a') (b * b') := by
  ext i j : 1
  refine Prod.ext ?_ ?_ <;> simp [prM, Matrix.mul_apply, Prod.fst_sum, Prod.snd_sum]
theorem prM_one : prM (1 : Matrix (Fin n) (Fin n) P) (1 : Matrix (Fin n) (Fin n) Q) = 1 := by
  ext i j : 1
  by_cases h : i = j
  · subst h; simp [prM]
  · simp [prM, Matrix.one_apply_ne h]
end Gen
section Split
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {n : ℕ}
theorem fst_splR_symm (y : (Ainf F ⊗[F] E) × (Af F ⊗[F] E)) :
    tensMap (E := E) (fstA F) (splR.symm y) = y.1 := by
  have h := congrArg Prod.fst (splR.apply_symm_apply y)
  rw [splR_apply, splT_apply] at h
  exact h
theorem snd_splR_symm (y : (Ainf F ⊗[F] E) × (Af F ⊗[F] E)) :
    tensMap (E := E) (sndA F) (splR.symm y) = y.2 := by
  have h := congrArg Prod.snd (splR.apply_symm_apply y)
  rw [splR_apply, splT_apply] at h
  exact h
def glM (a : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) (b : Matrix (Fin n) (Fin n) (Af F ⊗[F] E)) :
    Matrix (Fin n) (Fin n) (AF F ⊗[F] E) :=
  (prM a b).map (splR (F := F) (E := E)).symm
theorem glM_mul (a a' : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) (b b' : Matrix (Fin n) (Fin n) (Af F ⊗[F] E)) :
    glM a b * glM a' b' = glM (a * a') (b * b') := by
  unfold glM
  rw [← prM_mul]
  exact (Matrix.map_mul (f := ((splR (F := F) (E := E)).symm : (Ainf F ⊗[F] E) × (Af F ⊗[F] E) →+* AF F ⊗[F] E))).symm
theorem glM_one : glM (1 : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) (1 : Matrix (Fin n) (Fin n) (Af F ⊗[F] E)) = 1 := by
  unfold glM
  rw [prM_one]
  exact Matrix.map_one _ (map_zero _) (map_one _)
theorem glM_fst (a : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) (b : Matrix (Fin n) (Fin n) (Af F ⊗[F] E)) :
    (glM a b).map (tensMap (E := E) (fstA F)) = a := by
  ext i j
  simp [glM, prM, fst_splR_symm]
theorem glM_snd (a : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) (b : Matrix (Fin n) (Fin n) (Af F ⊗[F] E)) :
    (glM a b).map (tensMap (E := E) (sndA F)) = b := by
  ext i j
  simp [glM, prM, snd_splR_symm]
theorem mat_ext_spl {X Y : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)}
    (h1 : X.map (tensMap (E := E) (fstA F)) = Y.map (tensMap (E := E) (fstA F)))
    (h2 : X.map (tensMap (E := E) (sndA F)) = Y.map (tensMap (E := E) (sndA F))) : X = Y := by
  ext i j
  apply splT_bijective.1
  rw [splT_apply, splT_apply]
  exact Prod.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
def glPair (g₁ : GL (Fin n) (Ainf F ⊗[F] E)) (g₂ : GL (Fin n) (Af F ⊗[F] E)) :
    GL (Fin n) (AF F ⊗[F] E) where
  val := glM (g₁ : Matrix _ _ _) (g₂ : Matrix _ _ _)
  inv := glM ((g₁⁻¹ : GL (Fin n) _) : Matrix _ _ _) ((g₂⁻¹ : GL (Fin n) _) : Matrix _ _ _)
  val_inv := by rw [glM_mul, Units.mul_inv, Units.mul_inv, glM_one]
  inv_val := by rw [glM_mul, Units.inv_mul, Units.inv_mul, glM_one]
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
theorem JR_map (R R' : Type) [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R') :
    (JR R J).map (tensMap (E := E) φ) = JR R' J := by
  ext i j
  simp [JR, tensMap_inclR]
theorem unit_map (R R' : Type) [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
    (X : Matrix (Fin n) (Fin n) (R ⊗[F] E)) :
    (Formalism.UG.cT (sigR R σ) X * JR R J * X).map (tensMap (E := E) φ) =
      Formalism.UG.cT (sigR R' σ) (X.map (tensMap φ)) * JR R' J * X.map (tensMap φ) := by
  rw [Matrix.map_mul, Matrix.map_mul, ← Formalism.UG.P.incl_cT_map (sigR R σ) (sigR R' σ) (tensMap φ)
    (tensMap_sigR φ σ), JR_map]
theorem glPair_mem (g₁ : HA (Ainf F) σ J) (g₂ : HA (Af F) σ J) :
    glPair (HA.mat _ σ J g₁) (HA.mat _ σ J g₂) ∈ HR (AF F) σ J := by
  have h1 : Formalism.UG.cT (sigR (Ainf F) σ) (HA.mat _ σ J g₁ : Matrix (Fin n) (Fin n) _) * JR (Ainf F) J *
      (HA.mat _ σ J g₁ : Matrix (Fin n) (Fin n) _) = JR (Ainf F) J := g₁.2
  have h2 : Formalism.UG.cT (sigR (Af F) σ) (HA.mat _ σ J g₂ : Matrix (Fin n) (Fin n) _) * JR (Af F) J *
      (HA.mat _ σ J g₂ : Matrix (Fin n) (Fin n) _) = JR (Af F) J := g₂.2
  show Formalism.UG.cT (sigR (AF F) σ) (glM _ _) * JR (AF F) J * glM _ _ = JR (AF F) J
  apply mat_ext_spl
  · rw [unit_map, glM_fst, h1, JR_map]
  · rw [unit_map, glM_snd, h2, JR_map]
def haPair (g₁ : HA (Ainf F) σ J) (g₂ : HA (Af F) σ J) : HA (AF F) σ J :=
  (⟨glPair (HA.mat _ σ J g₁) (HA.mat _ σ J g₂), glPair_mem σ J g₁ g₂⟩ : HR (AF F) σ J)
variable {σ J}
end Split
end PI.UnitaryGroupMassFormula.MeasWCore


