-- Prove2me | Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:46.805212+00:00
-- url     : https://prove2.me/theorems/950f7600-cd69-51f1-a56e-180818a53b74
-- title:
--   Eisenstein Basic First
-- statement:
--   Definitions and structural lemmas for Eisenstein Basic First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Theorems.hex_6f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_hasSum_integral_finiteIdeleMeasure_of_invariant
import Theorems.hex_e4.hex_20.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteIdele_prod_local_mul
import Theorems.hex_98.hex_aa.Thm_GroundTheory_Automorphic_GodementSection_mem_units_iff_ord_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.RSEuler
open Nat Finset
noncomputable def mulExt (h : ℕ → ℕ → ℂ) (m : ℕ) : ℂ := if m = 0 then 0 else m.factorization.prod h
noncomputable def cst : ℝ := ∑' n : ℕ, ((n : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ n
end GlobalTheory.CompanionTheory.RSEuler
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (adeleAt finUnitAt finUnitsAt intUnitsAtS intUnitsAt
  hasSum_integral_finiteIdeleMeasure_of_invariant integral_finiteIdele_prod_local_mul
  mem_units_iff_ord_eq_zero)
open scoped NumberField.AdeleRing ValuativeRel ENNReal Classical
namespace GlobalTheory.CompanionTheory.RSEuler
open Ad3 Ad3.R
def od (b : Afˣ) : Pl →₀ ℤ := IdeleGroup.ordFinsupp ℚ (IdeleGroup.ofFinite b)
def Gf (S : Finset Pl) (G : ∀ v : Pl, (Qv v)ˣ → ℂ) (b : Afˣ) : ℂ :=
  ∏ᶠ v : {v : Pl // v ∉ S}, G v.1 (lf v.1 b)
def Hf (S : Finset Pl) (G : ∀ v : Pl, (Qv v)ˣ → ℂ) (b : Afˣ) : ℂ :=
  if ∀ v ∈ S, od b v = 0 then Gf S G b else 0
def Gd (S : Finset Pl) (G : ∀ v : Pl, (Qv v)ˣ → ℂ) (σ : ℝ) : Prop :=
  ∀ v ∉ S, (∀ a u : (Qv v)ˣ, GroundTheory.LocalField.ord (u : Qv v) = 0 → G v (a * u) = G v a) ∧
    (∀ a, G v a ≠ 0 → (a : Qv v) ∈ 𝒪[Qv v]) ∧ G v 1 = 1 ∧
    ∀ n : ℕ, ‖G v (unifUnit (Qv v) ^ n)‖ ≤ ((n : ℝ) + 1) ^ 2 * (pOf v : ℝ) ^ (-(n * σ))
def hh (vOf : ℕ → Pl) (S : Finset Pl) (G : ∀ v : Pl, (Qv v)ˣ → ℂ) (p e : ℕ) : ℂ :=
  if e = 0 then 1 else if vOf p ∈ S then 0 else G (vOf p) (unifUnit (Qv (vOf p)) ^ e)
def nm (hinj : Function.Injective pOf) (m : ℕ) : Pl →₀ ℤ :=
  (m.factorization.comapDomain pOf hinj.injOn).mapRange (fun n : ℕ => (n : ℤ)) rfl
abbrev QQ : Type := Afˣ ⧸ finiteIntegralUnits ℚ
end GlobalTheory.CompanionTheory.RSEuler
end


