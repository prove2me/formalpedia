-- Prove2me | Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:16:18.501709+00:00
-- url     : https://prove2.me/theorems/9da2ae66-dd78-521e-9ae1-56cb7e18401c
-- title:
--   WProof
-- statement:
--   Definitions and structural lemmas for WProof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WProof.lean

import Definitions.hex_51.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
section LocF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
end LocF
section Coords
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
def IntV {n : ℕ} (x : Fin n → Fv F v ⊗[F] E) : Prop := ∀ i, x i ∈ OEv (E := E) v
def mkS (e : Fv F v ⊗[F] E) (a b : Fv F v) : Fv F v ⊗[F] E :=
  sc (E := E) v a * e + sc (E := E) v b * (1 - e)
variable {v}
variable {e : Fv F v ⊗[F] E} {π₁ π₂ : Fv F v ⊗[F] E →+* Fv F v}
end Coords
section SD
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
structure SD (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) where
  e : Fv F v ⊗[F] E
  π₁ : Fv F v ⊗[F] E →+* Fv F v
  π₂ : Fv F v ⊗[F] E →+* Fv F v
  h1 : ∀ x, x * e = sc (E := E) v (π₁ x) * e
  h2 : ∀ x, x * (1 - e) = sc (E := E) v (π₂ x) * (1 - e)
  he1 : π₁ e = 1
  he2 : π₂ e = 0
  hsc : ∀ c : Fv F v, π₁ (sc (E := E) v c) = c ∧ π₂ (sc (E := E) v c) = c
  hσ1 : ∀ x, π₁ (sigR (Fv F v) σ x) = π₂ x
  hσ2 : ∀ x, π₂ (sigR (Fv F v) σ x) = π₁ x
  hO : ∀ x, x ∈ OEv (E := E) v ↔ π₁ x ∈ v.adicCompletionIntegers F ∧ π₂ x ∈ v.adicCompletionIntegers F
variable {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v)
def SD.kS {n : ℕ} (k₁ k₂ : Matrix (Fin n) (Fin n) (Fv F v)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) :=
  Matrix.of fun i j => mkS v D.e (k₁ i j) (k₂ i j)
def stdH (σ : E →ₐ[F] E) {n : ℕ} (x y : Fin n → Fv F v ⊗[F] E) : Fv F v ⊗[F] E :=
  ∑ i, sigR (Fv F v) σ (x i) * y i
end SD
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Main
section Core
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Core
end PI.LocMassTypW


