-- Prove2me | solution 1 for GlobalTheory.T.symmetricLevel_typePrime_datum_locally_small
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:30:40.459828+00:00
-- url     : https://prove2.me/submissions/0bea3fa8-2a4c-4292-9f09-f6b722ec731e

import Mathlib
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLevelTypePrimeDatumLocallySmall
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_81.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLevelTypePrimeDatumLocallySmallStatement
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_1e.hex_fe.Thm_Formalism_L2_Col_reduction_eq_zero_of_not_integral
import Theorems.hex_2f.hex_b3.Thm_GlobalTheory_SymLevelDatum_entB_add_smul
import Theorems.hex_56.hex_01.Thm_GlobalTheory_SymLevelDatum_intAt_add_iff
import Theorems.hex_1f.hex_35.Thm_GlobalTheory_SymLevelDatum_intAt_natCast
import Theorems.hex_1d.hex_17.Thm_GlobalTheory_SymLevelDatum_maps_lamY_iff
import Theorems.hex_d2.hex_76.Thm_GlobalTheory_SymLevelDatum_norm_addChar
import Theorems.hex_ef.hex_4d.Thm_GlobalTheory_SymLevelDatum_norm_unitV
import Theorems.hex_fb.hex_c3.Thm_GlobalTheory_SymLevelDatum_unitV_det_congr
import Theorems.hex_ba.hex_ab.Thm_P2M_GlobalTheory_SymLevelDatum_intAt_sum__82d10012e115
import Theorems.hex_df.hex_17.Thm_P2M_GlobalTheory_SymLevelDatum_redP_sum__8e1f749da15e
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
namespace GlobalTheory
namespace SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
section
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {K : Type} [Field K]
omit [StarRing E]
theorem lamGvS_congr (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {k r t j : ℕ} (hk : k ≤ r)
    {M M' : ℕ → ℕ → E} (hM : ∀ p p', p < r + j * t → p' < r + j * t → IntAt P (M p p'))
    (hM' : ∀ p p', p < r + j * t → p' < r + j * t → IntAt P (M' p p'))
    (h : ∀ p p', p < r + j * t → p' < r + j * t → redP P (M p p') = redP P (M' p p')) :
    lamGvS ψ χ k r t j M = lamGvS ψ χ k r t j M' := by
  unfold lamGvS
  have key : ∀ A : ℕ → ℕ → E, (∀ p p', p < r + j * t → p' < r + j * t → IntAt P (A p p')) →
      redP P (∑ i ∈ Finset.range (k - 1), A i (i + 1) + ∑ i ∈ Finset.range (r - k - 1), A (k + i) (k + i + 1)) =
        ∑ i ∈ Finset.range (k - 1), redP P (A i (i + 1)) +
          ∑ i ∈ Finset.range (r - k - 1), redP P (A (k + i) (k + i + 1)) := by
    intro A hA
    have h1 : ∀ i ∈ Finset.range (k - 1), IntAt P (A i (i + 1)) := fun i hi => by
      rw [Finset.mem_range] at hi
      exact hA _ _ (by omega) (by omega)
    have h2 : ∀ i ∈ Finset.range (r - k - 1), IntAt P (A (k + i) (k + i + 1)) := fun i hi => by
      rw [Finset.mem_range] at hi
      exact hA _ _ (by omega) (by omega)
    rw [reduction_add (intAt_sum' P _ _ h1) (intAt_sum' P _ _ h2), redP_sum' P _ _ h1, redP_sum' P _ _ h2]
  congr 1
  · rw [key M hM, key M' hM']
    congr 2
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact h _ _ (by omega) (by omega)
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact h _ _ (by omega) (by omega)
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hb : ∀ s : Fin t, r + i * t + s.1 < r + j * t := fun s => by
      have h1 := s.2
      have h2 : (i + 1) * t ≤ j * t := Nat.mul_le_mul_right t hi
      rw [Nat.add_mul, one_mul] at h2
      omega
    exact unitV_det_congr P _ (fun s s' => hM _ _ (hb s) (hb s')) (fun s s' => hM' _ _ (hb s) (hb s'))
      (fun s s' => h _ _ (hb s) (hb s'))
end
end SymLevelDatum
end GlobalTheory
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
namespace GlobalTheory
namespace SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
section
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
omit [StarRing E]
theorem redP_add_mul (hP : (q : 𝓞 E) ∈ P.asIdeal) (a : E) {b : E} (hb : IntAt P b) :
    redP P (a + q * b) = redP P a := by
  have hqb := (intAt_natCast P q).mul hb
  by_cases ha : IntAt P a
  · have : redP P (q : E) = 0 := by
      have := reduction_coe P (q : 𝓞 E)
      rw [map_natCast (algebraMap (𝓞 E) E)] at this
      rw [this, Ideal.Quotient.eq_zero_iff_mem.2 hP]
    rw [reduction_add ha hqb, reduction_mul (intAt_natCast P q) hb, this, zero_mul, add_zero]
  · rw [reduction_eq_zero_of_not_integral P ha, reduction_eq_zero_of_not_integral P (by rwa [intAt_add_iff P hqb])]
end
end SymLevelDatum
end GlobalTheory
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
namespace GlobalTheory
namespace SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
theorem locSmall_phiGS (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
    (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k rS r t j c' n' c n : ℕ) (hq : q ≠ 0)
    (hP : (q : 𝓞 E) ∈ P.asIdeal) (ha : n' + c' = r + (j - 1) * t) (hle : n' + c' ≤ n + c) (hk' : k ≤ n') (hk : k ≤ n)
    (hr : k ≤ r) :
    LocSmall q (LocE.lamY P q n' c' fun i => i + 1) (LocE.lamY P q n c fun i => i + 1)
      (LocE.PhiGS q ψ χ k rS r t j c' n' c n) 1 := by
  have hq' : (q : E) ≠ 0 := Nat.cast_ne_zero.2 hq
  refine ⟨fun x hx => ?_, fun x z hz => ?_, fun σ x => ?_⟩
  · rw [maps_lamY_iff P q hq hk' hk]
    unfold PhiGS at hx
    simp only at hx
    split_ifs at hx with h
    · intro p p' hp hp'
      exact h.1 p p' hp (ha ▸ hp')
    · exact absurd rfl hx
  · rw [maps_lamY_iff P q hq hk' hk] at hz
    unfold PhiGS
    have e := entB_add_smul q k c' n' c n (fun i => i + 1) (fun i => i + 1) x z (q : E)
    generalize entB q k c' n' c n (fun i => i + 1) (fun i => i + 1) (x + (q : E) • z) = M' at e
    generalize entB q k c' n' c n (fun i => i + 1) (fun i => i + 1) x = M at e
    generalize entB q k c' n' c n (fun i => i + 1) (fun i => i + 1) z = Z at e hz
    rw [ha] at hz hle
    have hI : ∀ p p', p < n + c → p' < r + (j - 1) * t → (IntAt P (M' p p') ↔ IntAt P (M p p')) := fun p p' hp hp' => by
      rw [e, intAt_add_iff P ((intAt_natCast P q).mul (hz p p' hp hp'))]
    have hD : ∀ p p', p < n + c → p' < r + (j - 1) * t → (IntAt P (M' p p' / q) ↔ IntAt P (M p p' / q)) :=
      fun p p' hp hp' => by
        rw [e, add_div, mul_div_cancel_left₀ _ hq', intAt_add_iff P (hz p p' hp hp')]
    have hR : ∀ p p', p < r + (j - 1) * t → p' < r + (j - 1) * t → redP P (M' p p') = redP P (M p p') :=
      fun p p' hp hp' => by
        rw [e, redP_add_mul P q hP _ (hz p p' (by omega) hp')]
    simp only
    refine @if_ctx_congr _ _ _ (_) (_) _ _ _ _ ?_ (fun h => ?_) (fun _ => rfl)
    · refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
      · exact forall₂_congr fun p p' => forall₂_congr fun hp hp' => hI p p' hp hp'
      · exact forall₂_congr fun p p' => forall₃_congr fun _ hp hp' => hD p p' hp hp'
      · refine forall₂_congr fun p' hp' => and_congr ?_ (forall₄_congr fun p hp _ _ => ?_)
        · rw [hR _ _ (by omega) (by omega)]
        · rw [hR _ _ hp (by omega)]
      · refine forall₂_congr fun p p' => forall₄_congr fun _ hp' hp _ => ?_
        rw [hR _ _ hp hp']
    · have hM : ∀ p p', p < r + (j - 1) * t → p' < r + (j - 1) * t → IntAt P (M p p') :=
        fun p p' hp hp' => h.1 p p' (by omega) hp'
      have hM' : ∀ p p', p < r + (j - 1) * t → p' < r + (j - 1) * t → IntAt P (M' p p') :=
        fun p p' hp hp' => (hI p p' (by omega) hp').2 (hM p p' hp hp')
      rw [lamGvS_congr P ψ χ hr hM' hM hR]
      congr 2
      exact unitV_det_congr P _ (fun s s' => hM' _ _ s.2 s'.2) (fun s s' => hM _ _ s.2 s'.2)
        (fun s s' => hR _ _ s.2 s'.2)
  · unfold PhiGS
    simp only
    split_ifs
    · unfold lamGvS
      rw [map_mul, map_mul, norm_mul, norm_mul, norm_addChar, one_mul, map_inv₀, norm_inv, map_prod, norm_prod]
      refine mul_le_one₀ (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_) (by positivity) ?_
      · rcases norm_unitV P σ (χ i) _ with h | h <;> rw [h] <;> norm_num
      · rcases norm_unitV P σ (χ (j - 1)) _ with h | h <;> rw [h] <;> norm_num
    · simp
end SymLevelDatum
end GlobalTheory
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
set_option maxHeartbeats 1000000
theorem solution : ∀ (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k rS r t j c' n' c n : ℕ), q ≠ 0 → (q : 𝓞 E) ∈ P.asIdeal → n' + c' = r + (j - 1) * t → n' + c' ≤ n + c → k ≤ n' → k ≤ n → k ≤ r → LocSmall q (LocE.lamY P q n' c' fun i => i + 1) (LocE.lamY P q n c fun i => i + 1) (LocE.PhiGS q ψ χ k rS r t j c' n' c n) 1 := by
  first | exact @GlobalTheory.SymLevelDatum.locSmall_phiGS | exact GlobalTheory.SymLevelDatum.locSmall_phiGS | (intros; apply GlobalTheory.SymLevelDatum.locSmall_phiGS <;> assumption)
