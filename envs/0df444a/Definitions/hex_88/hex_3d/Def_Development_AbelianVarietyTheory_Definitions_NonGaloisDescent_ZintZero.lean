-- Prove2me | Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:19:45.248383+00:00
-- url     : https://prove2.me/theorems/883d62dc-0e50-5fc6-ad9b-ab7a3660a42d
-- title:
--   Zint Zero
-- statement:
--   Definitions and structural lemmas for Zint Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ZintZero.lean

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
namespace GlobalTheory.RSJ
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (E) in

def pFin : Ad E →+* Af E := RingHom.snd (InfiniteAdeleRing E) (Af E)
def secRow {R : Type*} [CommRing R] (y : Fin a → R) : Matrix (Fin a) (Fin a) R :=
  Matrix.of fun i j => if (i : ℕ) + 1 = a then y j else (1 : Matrix (Fin a) (Fin a) R) i j
open Classical in

def secInv (y : Fin a → Cinf E) : GL (Fin a) (Cinf E) :=
  if h : IsUnit (secRow y).det then (Matrix.nonsingInvUnit (secRow y) h)⁻¹ else 1
def rowAct (ξ : Fin a → E) (g : GA E a) : Fin a → Ad E :=
  Matrix.vecMul (fun i => algebraMap E (Ad E) (ξ i)) (g : Matrix (Fin a) (Fin a) (Ad E))
variable (E) in

def natLat (N : ℕ) : Set (Af E) :=
  {x | ∃ z : Af E, (∀ v : HeightOneSpectrum (𝓞 E), z v ∈ v.adicCompletionIntegers E) ∧ x = (N : Af E) * z}
open Classical in

def indN (N : ℕ) (y : Fin a → Af E) : ℂ :=
  if ∀ i : Fin a, y i - (if (i : ℕ) + 1 = a then 1 else 0) ∈ natLat E N then 1 else 0
variable (E a) in

def detPow (x : ℝ) (g : GA E a) : ℝ := ‖((chiDet a (GlobalTheory.HeckeGal.Model.absPow E x) g : ℂˣ) : ℂ)‖
def Psi (φ φ' : GA E a → ℂ) (Φ : (Fin a → Cinf E) → ℂ) (N : ℕ) (g : GA E a) (y : Fin a → Ad E) : ℂ :=
  φ (g * infGL E a (secInv fun i => pInf E (y i))) * starRingEnd ℂ (φ' (g * infGL E a (secInv fun i => pInf E (y i)))) *
    Φ (fun i => pInf E (y i)) * indN N (fun i => pFin E (y i))
def thetaSum (φ φ' : GA E a → ℂ) (Φ : (Fin a → Cinf E) → ℂ) (N : ℕ) (g : GA E a) : ℂ :=
  ∑' ξ : {ξ : Fin a → E // ξ ≠ 0}, Psi φ φ' Φ N g (rowAct ξ.1 g)
def Zint (μ : Measure (GA E a)) (𝓕 : Set (GA E a)) (φ φ' : GA E a → ℂ) (Φ : (Fin a → Cinf E) → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∫ g in 𝓕, thetaSum φ φ' Φ N g * (detPow E a x g : ℂ) ∂μ
end GlobalTheory.RSJ


