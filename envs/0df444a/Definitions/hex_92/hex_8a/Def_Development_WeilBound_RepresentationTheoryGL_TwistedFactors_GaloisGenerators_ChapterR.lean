-- Prove2me | Definitions.hex_92.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_GaloisGenerators_ChapterR
-- name    : Development_WeilBound_RepresentationTheoryGL_TwistedFactors_GaloisGenerators_ChapterR
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:21:55.364158+00:00
-- url     : https://prove2.me/theorems/928a47ed-ef6f-530f-9e83-0ed92e53d9ae
-- title:
--   Chapter R
-- statement:
--   Definitions and structural lemmas for Chapter R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TwistedFactors/GaloisGenerators/ChapterR.lean

import Definitions.hex_ad.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_GaloisGenerators_IsGalGen
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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
def ChapterR : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [IsTotallyComplex F] [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [IsGalois F E] (l : ℕ), l.Prime → Module.finrank F E = l →
    (∃ η : HChar F, IsGalGen E l η) ∧
    (∀ (n : ℕ) (P : CG E n) (ι : Type) [Fintype ι] (m : ι → ℕ) (Ps : ∀ i, CG E (m i)),
      1 ≤ n → (∀ i, 1 ≤ m i) → 2 ≤ Fintype.card ι → ¬ IsIso P Ps) ∧
    ∀ η : HChar F, IsGalGen E l η →
      (∀ (n n' : ℕ) (π : CG F n) (π' : CG F n'), 1 ≤ n → 1 ≤ n' → π.IsUnitary → π'.IsUnitary →
        ∃ S₀ : Finset (HeightOneSpectrum (𝓞 F)), ∀ S, S₀ ⊆ S → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), Above S T →
          ∀ (α : Off F S → Fin n → ℂˣ) (β : Off F S → Fin n' → ℂˣ) (A : Off E T → Fin n → ℂˣ)
            (B : Off E T → Fin n' → ℂˣ), SatOff π S α → SatOff π' S β → BCFam α A → BCFam β B →
            ∀ s : ℂ, 2 < s.re → LS T A B s = ∏ k : Fin l, LS S α (fun v b => β v b * η.val v.1 ^ (k : ℕ)) s) ∧
      (∀ (n : ℕ) (π π' : CG F n), 1 ≤ n → SameBC E π π' → ∃ k : ℕ, k < l ∧ π' = π.twist (η ^ k)) ∧
      (∀ (n : ℕ) (π : CG F n) (ι : Type) [Fintype ι] (m : ι → ℕ) (Ps : ∀ i, CG E (m i)),
        1 ≤ n → (∀ i, 1 ≤ m i) → 2 ≤ Fintype.card ι → IsWL π Ps →
          ∃ k : ℕ, 0 < k ∧ k < l ∧ π = π.twist (η ^ k)) ∧
      (∀ (n : ℕ) (π : CG F n) (P : CG E n), 1 ≤ n → IsWL π (ι := Unit) (m := fun _ => n) (fun _ => P) →
        ∀ k : ℕ, 0 < k → k < l → π ≠ π.twist (η ^ k))
end PositivityTheory.Rg.Tf.ChR


