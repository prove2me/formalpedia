-- Prove2me | Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:45:58.990973+00:00
-- url     : https://prove2.me/theorems/af15faa4-c452-5c84-a3f0-55fb3de29a58
-- title:
--   Rd VZero Of Vanish
-- statement:
--   Definitions and structural lemmas for Rd VZero Of Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section left
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def sE (Bj : B.RealPlaceData k ρ Wp Wq) (e : p + ρ = n) (x : PBQ.XP k p ρ) : B.Mat k n := D.castM e (PBQ.sP Bj x)
open Classical in

def gI (Bj : B.RealPlaceData k ρ Wp Wq) (e : p + ρ = n) (Ψ : B.Mat k n → (Wq →L[ℂ] Wp)) (x : PBQ.XP k p ρ)
    (g : B.Mat k n) : Wq →L[ℂ] Wp :=
  if PBQ.GoodP Bj x then (Bj.π (Matrix.of x.1.1)).comp (Ψ (sE Bj e x * g)) else 0
def TI (Bj : B.RealPlaceData k ρ Wp Wq) (e : p + ρ = n) (Ψ : B.Mat k n → (Wq →L[ℂ] Wp)) (g : B.Mat k n) :
    Wq →L[ℂ] Wp :=
  ∫ x, PBQ.cP Bj x • gI Bj e Ψ x g ∂(PBQ.muXP Bj)
end left
section deriv
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.P.B4 Formalism.FourierDecayAlt.P.ChartIntegralLocal Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet
def VanishL (Bj : B.RealPlaceData k ρ Wp Wq) (e : p + ρ = n) (Ψ : B.Mat k n → (Wq →L[ℂ] Wp)) (U : Set (B.Mat k n)) :
    Prop :=
  ∀ y ∈ U, ∃ V : Set (B.Mat k n), IsOpen V ∧ y ∈ V ∧ ∃ K : Set (PBQ.XP k p ρ), IsCompact K ∧
    ∀ g ∈ V, g ∈ B.GV k n → ∀ x, PBQ.GoodP Bj x → x ∉ K → Ψ (sE Bj e x * g) = 0
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end deriv
section fold
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.P.CapelliWordSumExpansion
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end fold
section aa
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.P.CapelliWordSumExpansion
open Classical in

def cfA (m : ℕ) (hm : m ≤ n) (g : B.Mat k n) (c : Fin m → Fin (2 * n + k + 1)) : ℂ :=
  if StrictMono c then
    (Matrix.of fun a l : Fin m => herm (Hpk k n) (g *ᵥ bvec (c l)) (bvec (eI k n (Fin.castLE hm a)))).det
  else 0
open Classical in

def cfV (m : ℕ) (hm : m ≤ n) (g : B.Mat k n) (c : Fin m → Fin (2 * n + k + 1)) : ℂ :=
  if StrictMono (fun l => C3.keyS k n (c l)) then
    (Matrix.of fun a l : Fin m => (g⁻¹ *ᵥ bvec (eI k n (Fin.castLE hm a))) (c l)).det
  else 0
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end aa
section vlet
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end vlet
end Formalism.FourierDecayAlt.P.PartialBesselProperness


