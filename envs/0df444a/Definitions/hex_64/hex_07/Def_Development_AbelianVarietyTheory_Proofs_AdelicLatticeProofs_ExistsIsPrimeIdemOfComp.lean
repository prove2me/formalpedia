-- Prove2me | Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T13:30:28.850974+00:00
-- url     : https://prove2.me/theorems/64078785-5bcb-5ac1-bb52-aaf0bc5b3375
-- title:
--   Exists Is Prime Idem Of Comp
-- statement:
--   Definitions and structural lemmas for Exists Is Prime Idem Of Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsPrimeIdemOfComp.lean

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct
namespace GlobalTheory.CMPrimeIdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem conj_conj {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (x : E) : σ (σ x) = x := by
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  apply τ.injective
  rw [h.2.2.2, h.2.2.2, star_star]
variable (F E) in

def infPart : AE F E →+* Ainf F ⊗[F] E :=
  (Algebra.TensorProduct.map (AlgHom.fst F (Ainf F) (Af F) : AF F →ₐ[F] Ainf F) (AlgHom.id F E)).toRingHom
variable (F E) in

def swapAf : Af F ⊗[F] E →+* E ⊗[F] Af F := (Algebra.TensorProduct.comm F (Af F) E).toRingEquiv.toRingHom
def Comp (Φ : AE F E →+* FiniteAdeleRing (𝓞 E) E) : Prop :=
  (∀ z, infPart F E z = 0 → Φ z = 0 → z = 0) ∧
  (∀ s, ∃ z, infPart F E z = 0 ∧ Φ z = s) ∧
  (∀ x, Φ (incA F E x) = algebraMap _ _ x) ∧
  (∀ z, finPart F E z ∈ intAE F E ↔ ∀ Q, Φ z Q ∈ Q.adicCompletionIntegers E) ∧
  ∀ (a : AF F) Q, Φ (algebraMap _ _ a) Q = GlobalTheory.AdeleBaseChange.locMap F Q (a.2 (Q.under (𝓞 F)))
def IsDelta (Φ : AE F E →+* FiniteAdeleRing (𝓞 E) E) (P : HeightOneSpectrum (𝓞 E)) (e : AE F E) : Prop :=
  infPart F E e = 0 ∧ Φ e P = 1 ∧ ∀ Q, Q ≠ P → Φ e Q = 0
def Comparison₂ (P : HeightOneSpectrum (𝓞 E)) (e : AE F E) : Prop :=
  ∀ x : 𝓞 E, x ≠ 0 → (x ∈ P.asIdeal ↔ finPart F E (e * incA F E ((x : E)⁻¹)) ∉ intAE F E)
def cO (σ : E →ₐ[F] E) : 𝓞 E →+* 𝓞 E := RingOfIntegers.mapRingHom σ.toRingHom
theorem cO_coe (σ : E →ₐ[F] E) (x : 𝓞 E) : (cO σ x : E) = σ (x : E) := rfl
variable {σ : E →ₐ[F] E}
theorem cO_cO (h : IsCMExt F E σ) (x : 𝓞 E) : cO σ (cO σ x) = x := by
  apply RingOfIntegers.ext
  rw [cO_coe, cO_coe, conj_conj h]
def cP (h : IsCMExt F E σ) (P : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 E) :=
  HeightOneSpectrum.comap (cO σ) (fun x => ⟨cO σ x, cO_cO h x⟩) P
section
variable {Φ : AE F E →+* FiniteAdeleRing (𝓞 E) E}
variable (hΦ : Comp Φ)
include hΦ
end
end GlobalTheory.CMPrimeIdele


