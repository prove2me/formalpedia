-- Prove2me | Definitions.hex_57.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WField
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:28:30.622907+00:00
-- url     : https://prove2.me/theorems/577e1453-378d-5482-8e91-afecca5dcce2
-- title:
--   WField
-- statement:
--   Definitions and structural lemmas for WField, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WField.lean

import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Definitions.hex_04.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_TransitiveOverLocalRings
import Definitions.hex_5f.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SaturatedSplitLattice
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
section FieldW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def fA {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v) {n m : ℕ}
    (Z : Fin m → Fin n → Fv F v ⊗[F] E) : Matrix (Fin n) (Fin m) (Fv F v) :=
  Matrix.of fun i a => D.π₁ (Z a i)
def fB {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v) {n m : ℕ}
    (Z : Fin m → Fin n → Fv F v ⊗[F] E) : Matrix (Fin n) (Fin m) (Fv F v) :=
  Matrix.of fun i a => D.π₂ (Z a i)
end FieldW
def GramU : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (P : Frame E n r) (T : F),
    StdHyp σ J ψ → P.IsStd σ J T → ∀ (x : UIdx r → Fv F v ⊗[F] E) (a b : Fin (r + 1)),
      hR (Fv F v) σ J (∑ c, uMat v x c a • ratV (F := F) (Fv F v) (F0 P c))
        (∑ c, uMat v x c b • ratV (F := F) (Fv F v) (F0 P c)) =
      hR (Fv F v) σ J (ratV (F := F) (Fv F v) (F0 P a)) (ratV (F := F) (Fv F v) (F0 P b))
def UnipSplitF : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (P : Frame E n r) (Λ : Set (Fin n → E)) (T : F),
    StdHyp σ J ψ → P.IsStd σ J T → IsSDLoc σ J v Λ → UnramAt (E := E) v →
    etaV (E := E) v = 1 → LocMassOrdW.IsLatLoc v Λ →
    IsPrim v Λ (locF v (ratTup (F := F) (Fv F v) (F0 P))) →
    ∀ x : UIdx r → Fv F v ⊗[F] E, ∃ g : HA (Fv F v) σ J, ∀ b,
      lin (Fv F v) σ J g (ratV (F := F) (Fv F v) (F0 P b)) =
        ∑ a, uMat v x a b • ratV (F := F) (Fv F v) (F0 P a)
end PI.LocMassTypW


