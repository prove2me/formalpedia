-- Prove2me | Definitions.hex_ec.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_GaloisGenerators_LocRoots
-- name    : Development_WeilBound_RepresentationTheoryGL_TwistedFactors_GaloisGenerators_LocRoots
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T17:06:11.108478+00:00
-- url     : https://prove2.me/theorems/ec3cbac9-abba-512b-bd03-3f71d7ba2a79
-- title:
--   Loc Roots
-- statement:
--   Definitions and structural lemmas for Loc Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TwistedFactors/GaloisGenerators/LocRoots.lean

import Definitions.hex_92.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_GaloisGenerators_ChapterR
import Definitions.hex_17.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_NewtonLow
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep PositivityTheory.RgJS
namespace PositivityTheory.Rg.Tf.ChR
def PartE : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [IsTotallyComplex F] [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [IsGalois F E] (l : ℕ), l.Prime → Module.finrank F E = l → ∃ η : HChar F, IsGalGen E l η
def PartA : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (P : CG E n) (ι : Type) [Fintype ι] (m : ι → ℕ)
    (Ps : ∀ i, CG E (m i)), 1 ≤ n → (∀ i, 1 ≤ m i) → 2 ≤ Fintype.card ι → ¬ IsIso P Ps
def PartB : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [IsTotallyComplex F] [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [IsGalois F E] (l : ℕ), l.Prime → Module.finrank F E = l → ∀ η : HChar F, IsGalGen E l η →
    ∀ (n n' : ℕ) (π : CG F n) (π' : CG F n'), 1 ≤ n → 1 ≤ n' → π.IsUnitary → π'.IsUnitary →
      ∃ S₀ : Finset (HeightOneSpectrum (𝓞 F)), ∀ S, S₀ ⊆ S → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), Above S T →
        ∀ (α : Off F S → Fin n → ℂˣ) (β : Off F S → Fin n' → ℂˣ) (A : Off E T → Fin n → ℂˣ)
          (B : Off E T → Fin n' → ℂˣ), SatOff π S α → SatOff π' S β → BCFam α A → BCFam β B →
          ∀ s : ℂ, 2 < s.re → LS T A B s = ∏ k : Fin l, LS S α (fun v b => β v b * η.val v.1 ^ (k : ℕ)) s
def PartC : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [IsTotallyComplex F] [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [IsGalois F E] (l : ℕ), l.Prime → Module.finrank F E = l → ∀ η : HChar F, IsGalGen E l η →
    ∀ (n : ℕ) (π π' : CG F n), 1 ≤ n → SameBC E π π' → ∃ k : ℕ, k < l ∧ π' = π.twist (η ^ k)
def PartD : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [IsTotallyComplex F] [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [IsGalois F E] (l : ℕ), l.Prime → Module.finrank F E = l → ∀ η : HChar F, IsGalGen E l η →
    ∀ (n : ℕ) (π : CG F n) (ι : Type) [Fintype ι] (m : ι → ℕ) (Ps : ∀ i, CG E (m i)),
      1 ≤ n → (∀ i, 1 ≤ m i) → 2 ≤ Fintype.card ι → IsWL π Ps →
        ∃ k : ℕ, 0 < k ∧ k < l ∧ π = π.twist (η ^ k)
def PartF : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [IsTotallyComplex F] [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [IsGalois F E] (l : ℕ), l.Prime → Module.finrank F E = l → ∀ η : HChar F, IsGalGen E l η →
    ∀ (n : ℕ) (π : CG F n) (P : CG E n), 1 ≤ n → IsWL π (ι := Unit) (m := fun _ => n) (fun _ => P) →
      ∀ k : ℕ, 0 < k → k < l → π ≠ π.twist (η ^ k)
def LocRoots : Prop :=
  ∀ (l : ℕ) (ζ : ℂ), l.Prime → IsPrimitiveRoot ζ l → ∀ x : ℂ, ∏ k : Fin l, (1 - x * ζ ^ (k : ℕ)) = 1 - x ^ l
def RootsMs : Prop :=
  ∀ (l : ℕ) (ζ : ℂˣ), l.Prime → IsPrimitiveRoot ζ l → ∀ B B' : Multiset ℂˣ, B.map (· ^ l) = B'.map (· ^ l) →
    ∑ k : Fin l, B.map (· * ζ ^ (k : ℕ)) = ∑ k : Fin l, B'.map (· * ζ ^ (k : ℕ))
def SplitUnr : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (l : ℕ), l.Prime →
    Module.finrank F E = l → ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      (Nat.card {w : HeightOneSpectrum (𝓞 E) // Over w v} = l ∧ ∀ w : HeightOneSpectrum (𝓞 E), Over w v → HasDeg w v 1) ∨
      (Nat.card {w : HeightOneSpectrum (𝓞 E) // Over w v} = 1 ∧ ∀ w : HeightOneSpectrum (𝓞 E), Over w v → HasDeg w v l)
def PairNZ : Prop := ForSys fun q X _ A => ∀ x y : X, x ≠ y → ∀ (G : ℂ → ℂ) (σ₀ : ℝ),
  (∀ σ : ℝ, 0 < σ → AnalyticAt ℂ G σ) → (∀ σ : ℝ, σ₀ < σ → G σ = eul q (A x) (A y) σ) → G 1 ≠ 0
def DiagNZ : Prop := ForSys fun q X _ A => ∀ (x : X) (G : ℂ → ℂ) (σ₀ : ℝ),
  (∀ σ : ℝ, 0 < σ → AnalyticAt ℂ G σ) → (∀ σ : ℝ, σ₀ < σ → G σ = ((σ : ℂ) - 1) * eul q (A x) (A x) σ) → G 1 ≠ 0
def shf {W : Type} (q : W → ℕ) {X : Type} {d : X → ℕ} (A : ∀ x, W → Fin (d x) → ℂ) {ι : Type} (x : ι → X × ℝ) :
    W → (Σ i, Fin (d (x i).1)) → ℂ :=
  fun w p => A (x p.1).1 w p.2 * (q w : ℂ) ^ (-((x p.1).2 : ℂ))
def PoleOne : Prop := ForSys fun q X _ A => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (x : ι → X × ℝ),
  (∀ w, ‖∏ p, shf q A x w p‖ = 1) →
  (∃ (G : ℂ → ℂ) (σ₀ : ℝ), (∀ σ : ℝ, 0 < σ → AnalyticAt ℂ G σ) ∧
    ∀ σ : ℝ, σ₀ < σ → G σ = ((σ : ℂ) - 1) * eul q (shf q A x) (shf q A x) σ) →
  Subsingleton ι ∧ ∀ i, (x i).2 = 0
end PositivityTheory.Rg.Tf.ChR


