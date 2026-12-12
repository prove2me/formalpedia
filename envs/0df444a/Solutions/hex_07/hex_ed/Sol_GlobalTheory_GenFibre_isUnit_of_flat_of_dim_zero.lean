-- Prove2me | solution 1 for GlobalTheory.GenFibre.isUnit_of_flat_of_dim_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T13:04:20.183096+00:00
-- url     : https://prove2.me/submissions/d9ce9fe8-8ffe-4712-b1a4-c01d0a51c804

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_b1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkIdComapOfAffine
import Definitions.hex_9d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkGenerizationGermCompat
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Definitions.hex_1c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkIdealEqTopDimZero
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.GenFibre
namespace GlobalTheory.GenFibre
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] [IsLocalRing B]
    (φ : A →+* B) (hφ : φ.Flat) (hd : ringKrullDim B = 0) {a : A} (ha : a ∈ nonZeroDivisors A) :
    IsUnit (φ a) := by
  letI := φ.toAlgebra
  have : Module.Flat A B := hφ
  have hreg : IsSMulRegular B (a ^ 0 * a) := by
    rw [pow_zero, one_mul]; exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) ha
  haveI : Ring.KrullDimLE 0 B := Ring.krullDimLE_iff.2 (le_of_eq (by exact_mod_cast hd))
  by_contra hna
  have hm : φ a ∈ maximalIdeal B := hna
  obtain ⟨k, hk⟩ := Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 hm
  have hreg' : IsSMulRegular B (a ^ k) := by
    have := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) (pow_mem ha k)
    exact this
  have h1 : (a ^ k) • (1 : B) = (a ^ k) • (0 : B) := by
    rw [smul_zero, Algebra.smul_def, mul_one, map_pow, RingHom.algebraMap_toAlgebra, hk]
  exact one_ne_zero (hreg' h1)
end GlobalTheory.GenFibre
