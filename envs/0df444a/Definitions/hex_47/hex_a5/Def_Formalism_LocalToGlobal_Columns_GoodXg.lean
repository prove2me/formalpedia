-- Prove2me | Definitions.hex_47.hex_a5.Def_Formalism_LocalToGlobal_Columns_GoodXg
-- name    : Formalism_LocalToGlobal_Columns_GoodXg
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:08:58.126602+00:00
-- url     : https://prove2.me/theorems/47a5b640-4ec5-5060-9bce-8226a8c17a3f
-- title:
--   Good Xg
-- statement:
--   Definitions and structural lemmas for Good Xg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GoodXg.lean

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d2.hex_67.Thm_Formalism_L2_Col_absIrrChar_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV
section Good
variable {X : Fields} (Pr : Primes X)
theorem gxMemGs (i : Fin 2) {w : HeightOneSpectrum (𝓞 X.E)} (h : w ∈ Pr.vG i) : w ∈ Pr.vGs := by
  classical
  unfold Primes.vGs
  rw [Finset.mem_union]
  match i, h with
  | 0, h => exact Or.inl h
  | 1, h => exact Or.inr h
variable {m : ℕ} (Ch : Chars X Pr m) (r : ℕ) [∀ i, Fact (Pr.g i).Prime]
  (σ : X.K →+* ℂ) (teich : ∀ i : Fin 2, Formalism.CyclotomicNorms.Fbar (Pr.g i) →* ℂ) (ζ : ∀ i : Fin 2, ℕ → Formalism.CyclotomicNorms.Fbar (Pr.g i))
def gxLoc (i : Fin 2) (w : HeightOneSpectrum (𝓞 X.E)) (χw : GL (Fin r) (𝓞 X.E ⧸ w.asIdeal) → ℂ)
    (f : (ZMod (Pr.g i))[X]) : Prop :=
  ∃ e : (𝓞 X.E ⧸ w.asIdeal) ≃+* ZMod (Pr.g i),
    Formalism.L2.NT.IsIrrChar (fun x : GL (Fin r) (ZMod (Pr.g i)) => χw (Matrix.GeneralLinearGroup.map e.symm.toRingHom x)) ∧
      Formalism.L2.NT.InSeries (teich i) (ζ i)
        (fun x : GL (Fin r) (ZMod (Pr.g i)) => χw (Matrix.GeneralLinearGroup.map e.symm.toRingHom x)) f
def gxChiLab (i : Fin 2) (w : {w // w ∈ Pr.vGs}) (j : Fin m) (a : (ZMod (Pr.g i))ˣ) : Prop :=
  ∃ (e : (𝓞 X.E ⧸ w.1.asIdeal) ≃+* ZMod (Pr.g i)) (k : ℕ),
    (∀ x : (ZMod (Pr.g i))ˣ, σ ((Ch.chi j w (Units.map e.symm.toRingHom.toMonoidHom x) : X.Kˣ) : X.K) =
      teich i (algebraMap (ZMod (Pr.g i)) (Formalism.CyclotomicNorms.Fbar (Pr.g i)) (x : ZMod (Pr.g i))) ^ k) ∧
    algebraMap (ZMod (Pr.g i)) (Formalism.CyclotomicNorms.Fbar (Pr.g i)) (a : ZMod (Pr.g i)) = ζ i 1 ^ k
def gxGoodLab (i : Fin 2) (f : {w // w ∈ Pr.vG i} → (ZMod (Pr.g i))[X]) : Prop :=
  ∃ a : {w // w ∈ Pr.vG i} → Fin m → (ZMod (Pr.g i))ˣ,
    (∀ w j, gxChiLab Pr Ch σ teich ζ i ⟨w.1, gxMemGs Pr i w.2⟩ j (a w j)) ∧
      Formalism.CyclotomicNorms.IsGood r (Pr.g i) f a ∧ Formalism.CyclotomicNorms.IsGood r (Pr.g i) f (fun w j => (a w j)⁻¹)
def gxGood (χc : G0 X.E Pr.vGs r → ℂ) : Prop :=
  ∃ (χw : ∀ w : {w // w ∈ Pr.vGs}, GL (Fin r) (𝓞 X.E ⧸ w.1.asIdeal) → ℂ)
    (f : ∀ i : Fin 2, {w // w ∈ Pr.vG i} → (ZMod (Pr.g i))[X]),
    (∀ x : G0 X.E Pr.vGs r, χc x = ∏ w, χw w (x w)) ∧
      (∀ (i : Fin 2) (w : {w // w ∈ Pr.vG i}),
        gxLoc Pr r teich ζ i w.1 (χw ⟨w.1, gxMemGs Pr i w.2⟩) (f i w)) ∧
      ∀ i : Fin 2, gxGoodLab Pr Ch r σ teich ζ i (f i)
def XgSet : Set (G0 X.E Pr.vGs r → X.K) :=
  {χ | IsAbsIrrChar χ ∧ gxGood Pr Ch r σ teich ζ (fun x => σ (χ x))}
theorem XgSet_finite : (XgSet Pr Ch r σ teich ζ).Finite :=
  (absIrrChar_finite (G := G0 X.E Pr.vGs r) (K := X.K)).subset fun _ h => h.1
def XgC : Finset (G0 X.E Pr.vGs r → X.K) := (XgSet_finite Pr Ch r σ teich ζ).toFinset
end Good
end Formalism.L2.Col


