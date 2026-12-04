-- Prove2me | Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T07:55:19.653682+00:00
-- url     : https://prove2.me/theorems/3aeac346-3c3c-5c0e-ae2e-61658de0f3c0
-- title:
--   Bessel Datum Auxiliary Vector Orthogonal Image
-- statement:
--   Definitions and structural lemmas for Bessel Datum Auxiliary Vector Orthogonal Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BesselDatumAuxiliaryVectorOrthogonalImage.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_BesselCompare_cA_inc
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_BesselCompare_hA_add
import Theorems.hex_80.hex_70.Thm_GlobalTheory_BesselCompare_hA_smul
import Theorems.hex_e3.hex_fb.Thm_GlobalTheory_BesselCompare_hA_smul_right
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_BesselCompare_hA_vec
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RootExch
open GlobalTheory.BesselCompare (mt_mul mt_one hA_add hA_smul hA_smul_right hA_vec cA_inc)
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
def exF (d : BesselDatum A B ι) (ε : AE D) (i : Fin (d.ρ + 1)) (m : Measure (d.Ex ε i)) (β : GA D B → ℂ) :
    GA D B → ℂ := fun g => ∫ u, β ((u : GA D B) * g) ∂m
def toPosF (d : BesselDatum A B ι) (ε : AE D) (m : ∀ i, Measure (d.Ex ε i)) (p : ℕ) (β : GA D B → ℂ) : GA D B → ℂ :=
  ((List.finRange (d.ρ + 1)).filter fun i => decide (p ≤ i.1)).foldr (fun i β' => exF d ε i (m i) β') β
def moveF (P : PosDatum A B ι) (β : GA D B → ℂ) : GA D B → ℂ :=
  (List.finRange P.n).foldr (fun a β' => toPosF P.bes (P.ε a) (P.m a) (P.p a) β') β
def Lvl (β : GA D B → ℂ) : Prop :=
  ∃ U : Subgroup (GA D B), IsOpen (U : Set (GA D B)) ∧ ∀ k ∈ U, k ∈ GfC B → ∀ g, β (g * k) = β g
def Eqv (d : BesselDatum A B ι) (ψ : AddChar (AF D.host.F) ℂ) (ε : AE D) (β : GA D B → ℂ) : Prop :=
  ∀ n ∈ d.N, SuppAt ε B n → ∀ g, β (n * g) = d.psiN ψ n * β g
def IsK (B : HSp D) (v y : Fin B.rank → AE D) (k : GA D B) : Prop :=
  ∀ x, (mt B k).mulVec x = x + hA B x y • v - hA B x v • y
def iA (ι : A.V →ₗ[D.host.E] B.V) (t : Fin A.rank → AE D) : Fin B.rank → AE D :=
  ((frameMat B A ι).map (incA D)).mulVec t
def dual (d : BesselDatum A B ι) : Fin (d.ρ + 1) → B.V :=
  Fin.snoc (α := fun _ => B.V) d.f ((B.hD d.z d.z)⁻¹ • d.z)
def ExGe (d : BesselDatum A B ι) (ε : AE D) (p : ℕ) : Subgroup (GA D B) :=
  Subgroup.closure (⋃ l : Fin (d.ρ + 1), ⋃ _ : p ≤ l.1, d.ExSet ε l)
theorem suppAt_iff {ε : AE D} {g : GA D B} : SuppAt ε B g ↔ (ε + cA D ε) • (mt B g - 1) = mt B g - 1 :=
  ⟨fun h => Matrix.ext h, fun h i j => congrFun (congrFun h i) j⟩
theorem suppAt_one (ε : AE D) : SuppAt ε B 1 := by
  rw [suppAt_iff, mt_one, sub_self, smul_zero]
theorem suppAt_mul {ε : AE D} {g h : GA D B} (hg : SuppAt ε B g) (hh : SuppAt ε B h) : SuppAt ε B (g * h) := by
  have e : mt B (g * h) - 1 = (mt B g - 1) * mt B h + (mt B h - 1) := by
    rw [mt_mul, Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel]
  rw [suppAt_iff, e, smul_add, ← Matrix.smul_mul, suppAt_iff.1 hg, suppAt_iff.1 hh]
theorem suppAt_inv {ε : AE D} {g : GA D B} (hg : SuppAt ε B g) : SuppAt ε B g⁻¹ := by
  have h := suppAt_iff.1 hg
  have h1 : mt B g⁻¹ - 1 = (mt B g - 1) * (-mt B g⁻¹) := by
    rw [Matrix.mul_neg, Matrix.sub_mul, ← mt_mul, mul_inv_cancel, mt_one, Matrix.one_mul, neg_sub]
  rw [suppAt_iff, h1, ← Matrix.smul_mul, h]
def suppGrp (ε : AE D) (B : HSp D) : Subgroup (GA D B) where
  carrier := {g | SuppAt ε B g}
  one_mem' := suppAt_one ε
  mul_mem' := suppAt_mul
  inv_mem' := suppAt_inv
end GlobalTheory.RootExch
end


