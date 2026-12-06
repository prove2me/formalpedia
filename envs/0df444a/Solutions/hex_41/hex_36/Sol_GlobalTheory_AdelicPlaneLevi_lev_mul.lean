-- Prove2me | solution 1 for GlobalTheory.AdelicPlaneLevi.lev_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:26:37.157578+00:00
-- url     : https://prove2.me/submissions/172f2a4a-1c52-418e-bbfe-aa5f3df39e94

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
import Theorems.hex_0e.hex_96.Thm_GlobalTheory_LeviIso_IsFrame_lev_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.AdelicPlaneLevi
open Matrix
variable {R : Type} [CommRing R] {n : ℕ} (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)
variable {c J}
variable {x y : Fin n → R} (hxx : fR c J x x = 0) (hyy : fR c J y y = 0) (hxy : fR c J x y = 1)
  (hyx : fR c J y x = -1)
include hxx hyy hxy hyx

theorem solution (t s t' s' : R) (h1 : t * t' = 1) (h2 : s * s' = 1) :
    lev c J x y t s * lev c J x y t' s' = 1 := by
  have hmv : ∀ (a b : R) (u : Fin n → R),
      lev c J x y a b *ᵥ u = u + ((a - 1) * fR c J u y) • x - ((b - 1) * fR c J u x) • y := by
    intro a b u
    simp only [lev, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i
    simp only [fR, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum]
    have hx1 : ∀ w : Fin n → R, ∑ k : Fin n, x i * w k * u k = (∑ k : Fin n, u k * w k) * x i := by
      intro w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    have hy1 : ∀ w : Fin n → R, ∑ k : Fin n, y i * w k * u k = (∑ k : Fin n, u k * w k) * y i := by
      intro w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    simp only [← Finset.mul_sum]
    rw [hx1, hy1]; ring
  have hfl : ∀ (u a b : Fin n → R) (p q : R) (w : Fin n → R),
      fR c J (u + p • a - q • b) w = fR c J u w + p * fR c J a w - q * fR c J b w := by
    intro u a b p q w
    simp only [fR, dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hmul : ∀ u : Fin n → R, (lev c J x y t s * lev c J x y t' s') *ᵥ u = u := by
    intro u
    rw [← Matrix.mulVec_mulVec, hmv, hmv, hfl, hfl, hxx, hyy, hxy, hyx]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (fR c J u y * x i) * h1 - (fR c J u x * y i) * h2
  ext i j
  have h0 := congr_fun (hmul (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h0
