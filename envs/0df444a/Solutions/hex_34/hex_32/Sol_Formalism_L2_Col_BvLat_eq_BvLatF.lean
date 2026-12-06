-- Prove2me | solution 1 for Formalism.L2.Col.BvLat_eq_BvLatF
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:17:32.048947+00:00
-- url     : https://prove2.me/submissions/84b25683-3de7-40b9-b122-ecd60c1a53d2

import Mathlib
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Theorems.hex_a6.hex_8a.Thm_Formalism_L2_Col_Deco_Ok_LshKer_lattice
import Theorems.hex_bb.hex_80.Thm_Formalism_L2_Col_Deco_Ok_Lsh_lattice
import Theorems.hex_d4.hex_88.Thm_Formalism_L2_Col_Deco_Ok_locP_LshKer_ne
import Theorems.hex_33.hex_f4.Thm_Formalism_L2_Col_Fields_Ok_nonempty_Tau
import Theorems.hex_da.hex_1a.Thm_Formalism_L2_Col_round_locP_congr_fam
import Theorems.hex_17.hex_b9.Thm_Formalism_L2_Col_seenC_iff
import Theorems.hex_30.hex_3b.Thm_Formalism_L2_Col_sepElt_of_ok
import Theorems.hex_70.hex_cf.Thm_Formalism_L2_Col_tauOfC_pullW
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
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

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.LogVandermondeBounds
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
theorem solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (j : ℕ) {w : HeightOneSpectrum (𝓞 X.K)}
    (hw : seenC Pr u w) (P : {P // P ∈ Pr.vT u}) (d : ColDeco X Pr u (R.N j)) :
    haveI := hX.nonempty_Tau
    localization₂ w.asIdeal (BvLat W u j P d) = localization₂ w.asIdeal (BvLatF W u j (tauOfC w P.1) P d) := by
  haveI := hX.nonempty_Tau
  have ha := sepElt_of_ok hPr u
  unfold BvLat BvLatF delAtr
  refine round_locP_congr_fam X.emb (W.lamTrue u j) w (fun _ => d.2.LshKer_lattice ha P) (fun τ => ?_) (fun τ => ?_)
  · by_cases hτ : τ = tauOfC w P.1
    · rw [if_pos hτ]; exact d.2.LshKer_lattice ha P
    · rw [if_neg hτ]; exact d.2.Lsh_lattice
  · by_cases hτ : τ = tauOfC w P.1
    · rw [if_pos hτ]
      exact ⟨fun x hx => ⟨1, by rw [map_one]; exact one_notMem w, by rwa [one_smul]⟩,
        fun x hx => ⟨1, by rw [map_one]; exact one_notMem w, by rwa [one_smul]⟩⟩
    · rw [if_neg hτ]
      have hQ := (seenC_iff hPr u w).1 hw τ
      have hne : (⟨pullW τ w, hQ⟩ : {P // P ∈ Pr.vT u}) ≠ P := by
        intro h
        apply hτ
        have := tauOfC_pullW hX hPr u w τ hQ
        rw [← this]
        exact congrArg (tauOfC w) (congrArg Subtype.val h)
      have e := d.2.locP_LshKer_ne ha hne
      constructor
      · intro x hx
        have h1 : x ∈ localization₂ (pullW τ w).asIdeal (d.1.LshKer P) := le_locP _ _ hx
        rw [e] at h1
        obtain ⟨s, hs, hsx⟩ := (mem_locP _ _ _).1 h1
        exact ⟨s, hs, hsx⟩
      · intro x hx
        have h1 : x ∈ localization₂ (pullW τ w).asIdeal d.1.Lsh := le_locP _ _ hx
        rw [← e] at h1
        obtain ⟨s, hs, hsx⟩ := (mem_locP _ _ _).1 h1
        exact ⟨s, hs, hsx⟩
