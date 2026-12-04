-- Prove2me | Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:05:21.680794+00:00
-- url     : https://prove2.me/theorems/f4c08f0a-a607-5a6f-b8eb-efa8915f934f
-- title:
--   Local Additive Char Apply
-- statement:
--   Definitions and structural lemmas for Local Additive Char Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalAdditiveCharApply.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Theorems.hex_66.hex_b9.Thm_GlobalTheory_BaseChars_nonempty_equiv_zmod
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open Formalism.L2.Host (HChar atFin IsUnitAt)
noncomputable section
namespace GlobalTheory.TrueChars
def liftHom {K : Type} [Field K] (σ : K →+* ℂ) {G : Type} [Monoid G] (f : G →* ℂ) (h : ∀ g, ∃ y, σ y = f g) : G →* K where
  toFun g := (h g).choose
  map_one' := σ.injective (by rw [(h 1).choose_spec, map_one, map_one])
  map_mul' a b := σ.injective (by
    rw [map_mul σ, (h (a * b)).choose_spec, (h a).choose_spec, (h b).choose_spec, map_mul])
open Classical in

def pullUnit {K : Type} [Field K] (σ : K →+* ℂ) (z : ℂ) : Kˣ := if h : ∃ y : Kˣ, σ y = z then h.choose else 1
section ZMod
variable {K : Type} [Field K] (σ : K →+* ℂ) {p : ℕ} (hp : p.Prime)
  (hr : ∀ z : ℂ, z ^ (p * (p - 1)) = 1 → ∃ y, σ y = z)
def omK (om : (ZMod p)ˣ →* ℂˣ) : (ZMod p)ˣ →* Kˣ :=
  (liftHom σ ((Units.coeHom ℂ).comp om) fun a => hr _ (by
    haveI := Fact.mk hp
    have h1 : a ^ (p - 1) = 1 := ZMod.units_pow_card_sub_one_eq_one p a
    rw [← map_pow, mul_comm, pow_mul, h1, one_pow, map_one])).toHomUnits
def psiK : AddChar (ZMod p) K :=
  haveI : NeZero p := ⟨hp.ne_zero⟩
  AddChar.toMonoidHomEquiv.symm (liftHom σ (ZMod.stdAddChar (N := p)).toMonoidHom fun a => hr _ (by
    have h1 : a ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [← map_pow, pow_mul, h1, one_pow, map_one]))
end ZMod
variable {X : Fields} {Pr : Primes X}
open Classical in

def idx (w : {w // w ∈ Pr.vGs}) : Fin 2 := if w.1 ∈ Pr.vG 0 then 0 else 1
theorem idx_mem (w : {w // w ∈ Pr.vGs}) : w.1 ∈ Pr.vG (idx w) := by
  classical
  unfold idx
  split_ifs with h
  · exact h
  · have h2 := w.2
    unfold Primes.vGs at h2
    exact (Finset.mem_union.1 h2).resolve_left h
def resEquiv (hPr : Pr.Ok) {i : Fin 2} {w : HeightOneSpectrum (𝓞 X.E)} (hi : w ∈ Pr.vG i) :
    (𝓞 X.E ⧸ w.asIdeal) ≃+* ZMod (Pr.g i) :=
  Classical.choice (GlobalTheory.BaseChars.nonempty_equiv_zmod (hPr.g_prime i) w (hPr.vG_norm i w hi))
def trueChars (hPr : Pr.Ok) {m : ℕ} (σ₀ : X.K →+* ℂ)
    (hr : ∀ (i : Fin 2) (z : ℂ), z ^ (Pr.g i * (Pr.g i - 1)) = 1 → ∃ y, σ₀ y = z)
    (om : ∀ i : Fin 2, (ZMod (Pr.g i))ˣ →* ℂˣ) (mu : Fin m → HChar X.E) (eta : HChar X.E) (xi0 : X.E) :
    Chars X Pr m where
  psi0 w := ((psiK σ₀ (hPr.g_prime (idx w)) (hr (idx w))).compAddMonoidHom
    (resEquiv hPr (idx_mem w)).toAddMonoidHom).mulShift (redP w.1 xi0)
  chi j w := ((omK σ₀ (hPr.g_prime (idx w)) (hr (idx w)) (om (idx w))).comp
    (Units.map (resEquiv hPr (idx_mem w)).toMonoidHom)) ^ (2 * (j.1 + 1))
  muVal j v := pullUnit σ₀ ((mu j).valTw 0 v)
  etaVal v := pullUnit σ₀ (eta.valTw (1 / 2) v)
section Props
variable (hPr : Pr.Ok) {m : ℕ} (σ₀ : X.K →+* ℂ)
  (hr : ∀ (i : Fin 2) (z : ℂ), z ^ (Pr.g i * (Pr.g i - 1)) = 1 → ∃ y, σ₀ y = z)
  (om : ∀ i : Fin 2, (ZMod (Pr.g i))ˣ →* ℂˣ) (mu : Fin m → HChar X.E) (eta : HChar X.E) (xi0 : X.E)
end Props
end GlobalTheory.TrueChars


