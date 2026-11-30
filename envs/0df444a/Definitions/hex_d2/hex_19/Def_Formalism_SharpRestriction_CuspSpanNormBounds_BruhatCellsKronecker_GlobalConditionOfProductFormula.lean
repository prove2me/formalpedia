-- Prove2me | Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T08:08:59.448789+00:00
-- url     : https://prove2.me/theorems/d219e370-7011-4edc-a557-6ad381107215
-- title:
--   Global Condition Of Product Formula
-- statement:
--   Definitions and structural lemmas for Global Condition Of Product Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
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
namespace Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
section Diff
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
structure DiffHyp : Prop where
  hinv : ∀ x, sig (sig x) = x
  hfix : ∀ x : E, sig x = x → ∃ a : F, algebraMap F E a = x
  hδ : ∀ p, δ p ≠ 0
  dual : ∀ p (w : (A p).Ep), (∀ y ∈ (A p).O, (A p).psiE (w * y) = 1) ↔ w * algebraMap _ _ (δ p) ∈ (A p).O
  opn : ∀ p, IsOpen ((A p).O : Set (A p).Ep)
  top : ∀ p, IsTopologicalRing (A p).Ep
  cjcj : ∀ p x, (A p).cj ((A p).cj x) = x
  cjfix : ∀ p x, (A p).cj x = x → ∃ b, algebraMap (A p).Fp (A p).Ep b = x
  sa : ∀ U : ∀ p, AddSubgroup (A p).Ep, (∀ p, IsOpen (U p : Set (A p).Ep)) →
    {p | (U p : Set (A p).Ep) ≠ ((A p).O : Set (A p).Ep)}.Finite →
    ∀ x : ∀ p, (A p).Ep, {p | x p ∉ (A p).O}.Finite → ∃ t : E, ∀ p, (A p).ιE t - x p ∈ U p
  pf : ∀ x : E, (Function.mulSupport fun p => (A p).psiE ((A p).ιE x)).Finite ∧
    ∏ᶠ p, (A p).psiE ((A p).ιE x) = Complex.exp (2 * Real.pi * Complex.I * (((Algebra.trace ℚ E x : ℚ) : ℂ)))
def Uw (p : HeightOneSpectrum (𝓞 F)) (w : (A p).Ep) : AddSubgroup (A p).Ep :=
  (A p).O.toAddSubgroup ⊓ (A p).O.toAddSubgroup.comap (AddMonoidHom.mulLeft (w * algebraMap _ _ (δ p)))
variable {A δ}
variable (H : DiffHyp A δ)
include H
def chiX (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (p : HeightOneSpectrum (𝓞 F)) (x : E) : AddChar (𝓞 E) ℂ :=
  (A p).psiE.compAddMonoidHom
    (((A p).ιE.toAddMonoidHom.comp (AddMonoidHom.mulLeft x)).comp (algebraMap (𝓞 E) E).toAddMonoidHom)
end Diff
section RecD
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
open scoped ComplexOrder
variable {D : Formalism.BasicNotions.D7}
def LocalModelsAtRemainingPrimes (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (m s : ℕ) : Prop :=
  let ν := nu D.R.rS (m + 1) (m + s)
  let L := La M δ ν s
  ∀ (T T' : ℕ), 0 < T → 0 < T' → T ≡ T' [MOD (Lat.gS D) ^ 2] → Nat.Coprime T (Lat.gS D) → Nat.Coprime T' (Lat.gS D) →
  ∀ (hs : 1 ≤ s),
    Gfin δ M T T' ∧
    (∀ (h h' : Point D.host.E m) (t t' : D.host.E) (ht : t ≠ 0) (ht' : t' ≠ 0),
      Kglob δ M T T' (m + s) (ptApp h t ht s hs) (ptApp h' t' ht' s hs) ≠ 0 →
        t⁻¹ - t'⁻¹ ∈ LaP (D := D) ν s ∧ (m + s = D.R.rS + 1 → s = 1 → t = t')) ∧
    ∀ (ι : Type) [Fintype ι] (hd : ι → Point D.host.E m),
      (∀ x y p, detNrmP M δ T T' p (hd x) = detNrmP M δ T T' p (hd y)) →
      ∃ Th : D.host.E → Matrix ι ι ℂ,
        (∀ t, (Th t).PosSemidef) ∧ (∀ t, ∀ l ∈ L, Th (t + l) = Th t) ∧
        (∀ (t : D.host.E) (ht : t ≠ 0), (Th t - Matrix.of fun x y =>
          ∏ᶠ p, ((((M p).modK (blkMod δ T T' p (m + 1) s t * blkMod δ T T' p (m + 1) s t)) ^
            (s * (s - 1) / 2) : ℝ) : ℂ) *
            locK M δ T T' p (m + s) (ptApp (hd x) t ht s hs) (ptApp (hd y) t ht s hs)).PosSemidef) ∧
        ∃ S : Finset D.host.E, (∀ a ∈ S, ∀ b ∈ S, a - b ∈ L → a = b) ∧
          (∀ t, Th t ≠ 0 → ∃ a ∈ S, t - a ∈ L) ∧
          ∀ x0 : ι, ((((∏ᶠ p, (detNrmP M δ T T' p (hd x0)) ^ (-(2 * (s : ℤ)))) : ℝ) : ℂ) •
            (Matrix.of fun x y => ∏ᶠ p, locK M δ T T' p m (hd x) (hd y)) - ∑ a ∈ S, Th a).PosSemidef
end RecD
section LaPS
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
section G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
variable {ell : ℕ} (sg : SplitAt A.Fp A.Ep A.cj ell)
end G
variable {D : Formalism.BasicNotions.D7}
def tModInv (δ : ∀ p, (D.s.atP p).Fp) (p : PlF D) (ν s : ℕ) (x : D.host.E) : (D.s.atP p).Ep :=
  algebraMap _ _ ((δ p * ((oth p : ℕ) : (D.s.atP p).Fp)⁻¹) ^ ν) *
    (twist p s ((D.s.atP p).ιE x) * algebraMap _ _ ((gpart p : ℕ) : (D.s.atP p).Fp))
end LaPS
section Red
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices Formalism.MainNotions Formalism.MainNotions.S
variable {D : Formalism.BasicNotions.D7}
def LocalGeneratorsModelsAgree (D : Formalism.BasicNotions.D7) {Y : TermTie D} (X : TermLocs D Y) (cN : D.what₂.Word → D.what₂.Word → ℝ) : Prop :=
  4 * D.R.rS + 8 ≤ D.R.k →
    ∃ (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
      (hA : ∀ p, Agree δ M p), G2 δ M (X δ M hA) cN ∧
      (∀ m s, 1 ≤ s → m + s ≤ D.R.rS + 1 → LocalModelsAtRemainingPrimes δ M m s)
variable {eps : ℝ} (Fm : FamP eps) {Y : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i)}
end Red
end Formalism.MainNotions.BridgeLemma
end


